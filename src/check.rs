//! Conservative static proofs about entries. Inconclusive cases are not reported.

use crate::ast::{Entry, Expr, ExprKind, Span};
use crate::desugar::{CScope, NameResolution, Program, Stream};
use crate::diag::Diagnostic;
use crate::num::Num;
use crate::read;
use std::cmp::Ordering;
use std::collections::HashSet;
use std::sync::Arc;

/// Free names used in source one edit away from a defined name are likely typos.
pub fn likely_typos(prog: &Program) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    let mut seen = HashSet::new();
    for stream in &prog.streams {
        let inputs: HashSet<&str> = stream.params.iter().map(|p| p.name.as_str()).collect();
        for entry in &stream.entries {
            match &entry.scope {
                CScope::Range { lo, hi, .. } => {
                    visit_expr(lo, prog, &inputs, &mut seen, &mut out);
                    visit_expr(hi, prog, &inputs, &mut seen, &mut out);
                }
                CScope::Catcher { .. } => {}
            }
            visit_expr(&entry.value, prog, &inputs, &mut seen, &mut out);
        }
    }
    out.sort_by_key(|d| d.location().map_or(usize::MAX, |span| span.start));
    out
}

fn visit_expr(
    expr: &Expr,
    prog: &Program,
    inputs: &HashSet<&str>,
    seen: &mut HashSet<(Span, String)>,
    out: &mut Vec<Diagnostic>,
) {
    expr.walk(&mut |node| {
        if let ExprKind::Name(name) = &node.kind {
            visit_name(node.span, name, prog, inputs, seen, out);
        }
    });
}

fn visit_name(
    span: Span,
    name: &str,
    prog: &Program,
    inputs: &HashSet<&str>,
    seen: &mut HashSet<(Span, String)>,
    out: &mut Vec<Diagnostic>,
) {
    if seen.contains(&(span, name.to_string())) {
        return;
    }
    if crate::read::is_native_name(name) {
        return;
    }
    if !matches!(
        prog.resolve_name(name, inputs.contains(name)),
        NameResolution::Free
    ) {
        return;
    }

    let mut candidates: Vec<String> = prog.index.keys().cloned().collect();
    candidates.extend(inputs.iter().map(|name| (*name).to_string()));
    candidates.sort();
    candidates.dedup();

    let mut target: Option<&str> = None;
    let mut ambiguous = false;
    for candidate in &candidates {
        if !one_edit_apart(name, candidate) {
            continue;
        }
        let accessible = if inputs.contains(candidate.as_str()) {
            matches!(prog.resolve_name(candidate, true), NameResolution::Input)
        } else if prog.index.contains_key(candidate) {
            matches!(prog.resolve_name(candidate, false), NameResolution::Stream(_))
        } else {
            false
        };
        if !accessible {
            continue;
        }
        if target.is_some() {
            ambiguous = true;
            break;
        }
        target = Some(candidate);
    }
    let Some(target) = target.filter(|_| !ambiguous) else {
        return;
    };

    seen.insert((span, name.to_string()));
    out.push(
        Diagnostic::warning(
            "likely-typo",
            format!("`{name}` may be a typo for `{target}`"),
        )
        .primary(span, format!("did you mean `{target}`?")),
    );
}

fn one_edit_apart(a: &str, b: &str) -> bool {
    let mut a = a.chars();
    let mut b = b.chars();
    loop {
        let a_before = a.as_str();
        let b_before = b.as_str();
        match (a.next(), b.next()) {
            (Some(ac), Some(bc)) if ac == bc => {}
            (Some(_), Some(_)) => {
                return a.as_str() == b.as_str()
                    || a.as_str() == b_before
                    || a_before == b.as_str();
            }
            (Some(_), None) => return a.as_str().is_empty(),
            (None, Some(_)) => return b.as_str().is_empty(),
            (None, None) => return false,
        }
    }
}

#[cfg(test)]
mod typo_tests {
    use super::one_edit_apart;

    #[test]
    fn exactly_one_unicode_scalar_edit() {
        for (a, b, expected) in [
            ("", "", false),
            ("", "é", true),
            ("é", "", true),
            ("a", "a", false),
            ("é", "ø", true),
            ("café", "cafés", true),
            ("café", "cafè", true),
            ("café", "cfe", false),
            ("ab", "ba", false),
            ("aaaa", "aaba", true),
            ("abc", "axbc", true),
            ("abc", "axbd", false),
            ("abc", "abcdef", false),
        ] {
            assert_eq!(one_edit_apart(a, b), expected, "{a:?} {b:?}");
            assert_eq!(one_edit_apart(b, a), expected, "{b:?} {a:?}");
        }
    }
}

/// Later plain entries together cover this entry wherever the reader can reach it.
#[derive(Clone, Debug)]
pub struct NeverWinsProof {
    pub entry: Span,
    coverage: ProofCoverage,
}

#[derive(Clone, Debug)]
enum ProofCoverage {
    Catcher(Span),
    Range {
        root: Arc<Node>,
        cells: usize,
        first: usize,
        last: usize,
    },
}

impl NeverWinsProof {
    /// The later entries used by this proof, in source order.
    pub fn covered_by(&self) -> Vec<Span> {
        let mut spans = Vec::new();
        match &self.coverage {
            ProofCoverage::Catcher(span) => spans.push(*span),
            ProofCoverage::Range {
                root,
                cells,
                first,
                last,
            } => {
                witnesses(root, 0, cells - 1, *first, *last, &mut spans);
            }
        }
        spans.sort_by_key(|s| (s.start, s.end));
        spans.dedup();
        spans
    }
}

enum Coverage {
    Range(Num, Num),
    Catcher,
}

/// A persistent union of closed intervals, represented by endpoint points and open
/// intervals between them. Snapshots share nodes, so proofs need not copy witnesses.
#[derive(Debug)]
struct Node {
    full: bool,
    witness: Option<Span>,
    left: Option<Arc<Node>>,
    right: Option<Arc<Node>>,
}

/// Proves whole entries unreachable. This deliberately does not attempt per-key proofs.
pub fn never_winning_entries(prog: &Program) -> Vec<NeverWinsProof> {
    let mut proofs = Vec::new();
    // Error recovery can give an entry a span that includes skipped source.
    if !crate::parse::parse(&prog.src).diags.is_empty() {
        return proofs;
    }
    // Constant expressions cannot refer to this program. An empty program lets the
    // reader evaluate them without rescanning all streams for each endpoint.
    let constants = Program {
        src: prog.src.clone(),
        streams: Vec::new(),
        index: Default::default(),
    };
    for stream in &prog.streams {
        // Same-coordinate self-reads see only earlier entries. Exclude every stream
        // that could initiate such a read, directly or through an input/other stream.
        if !cannot_call_stream(prog, stream) {
            continue;
        }
        let scopes: Vec<_> = stream
            .entries
            .iter()
            .map(|e| coverage(&constants, &e.scope))
            .collect();
        let mut endpoints: Vec<Num> = scopes
            .iter()
            .filter_map(|scope| match scope {
                Some(Coverage::Range(lo, hi)) => Some((lo, hi)),
                _ => None,
            })
            .flat_map(|(lo, hi)| [lo.clone(), hi.clone()])
            .collect();
        endpoints.sort_by(Num::cmp_num);
        endpoints.dedup_by(|a, b| a.cmp_num(b) == Ordering::Equal);
        let cells = if endpoints.is_empty() {
            0
        } else {
            endpoints.len() * 2 - 1
        };
        let mut root: Option<Arc<Node>> = None;
        let mut catcher = None;
        for (i, entry) in stream.entries.iter().enumerate().rev() {
            match &scopes[i] {
                Some(Coverage::Catcher) => {
                    if let Some(span) = catcher {
                        proofs.push(NeverWinsProof {
                            entry: entry.span,
                            coverage: ProofCoverage::Catcher(span),
                        });
                    }
                    if entry.block().is_none() {
                        catcher = Some(entry.span);
                    }
                }
                Some(Coverage::Range(lo, hi)) => {
                    let first = 2 * endpoints
                        .binary_search_by(|n| n.cmp_num(lo))
                        .expect("endpoint exists");
                    let last = 2 * endpoints
                        .binary_search_by(|n| n.cmp_num(hi))
                        .expect("endpoint exists");
                    if root
                        .as_ref()
                        .is_some_and(|n| covered(n, 0, cells - 1, first, last))
                    {
                        proofs.push(NeverWinsProof {
                            entry: entry.span,
                            coverage: ProofCoverage::Range {
                                root: Arc::clone(root.as_ref().expect("covered root")),
                                cells,
                                first,
                                last,
                            },
                        });
                    }
                    if entry.block().is_none() {
                        root = Some(insert(root.as_ref(), 0, cells - 1, first, last, entry.span));
                    }
                }
                None => {}
            }
        }
    }
    proofs.sort_by_key(|p| (p.entry.start, p.entry.end));
    proofs
}

fn insert(
    node: Option<&Arc<Node>>,
    lo: usize,
    hi: usize,
    first: usize,
    last: usize,
    span: Span,
) -> Arc<Node> {
    if let Some(node) = node
        && node.full {
            return Arc::clone(node);
        }
    if first <= lo && hi <= last {
        return Arc::new(Node {
            full: true,
            witness: Some(span),
            left: None,
            right: None,
        });
    }
    let mid = lo + (hi - lo) / 2;
    let mut left = node.and_then(|n| n.left.clone());
    let mut right = node.and_then(|n| n.right.clone());
    if first <= mid {
        left = Some(insert(left.as_ref(), lo, mid, first, last, span));
    }
    if last > mid {
        right = Some(insert(right.as_ref(), mid + 1, hi, first, last, span));
    }
    let full = left.as_ref().is_some_and(|n| n.full) && right.as_ref().is_some_and(|n| n.full);
    Arc::new(Node {
        full,
        witness: None,
        left,
        right,
    })
}

fn covered(node: &Node, lo: usize, hi: usize, first: usize, last: usize) -> bool {
    if node.full {
        return true;
    }
    if first <= lo && hi <= last {
        return false;
    }
    let mid = lo + (hi - lo) / 2;
    (first > mid
        || node
            .left
            .as_ref()
            .is_some_and(|n| covered(n, lo, mid, first, last)))
        && (last <= mid
            || node
                .right
                .as_ref()
                .is_some_and(|n| covered(n, mid + 1, hi, first, last)))
}

fn witnesses(node: &Node, lo: usize, hi: usize, first: usize, last: usize, out: &mut Vec<Span>) {
    if let Some(span) = node.witness {
        out.push(span);
        return;
    }
    let mid = lo + (hi - lo) / 2;
    if first <= mid {
        witnesses(
            node.left.as_ref().expect("covered left"),
            lo,
            mid,
            first,
            last,
            out,
        );
    }
    if last > mid {
        witnesses(
            node.right.as_ref().expect("covered right"),
            mid + 1,
            hi,
            first,
            last,
            out,
        );
    }
}

fn cannot_call_stream(prog: &Program, stream: &Stream) -> bool {
    let mut safe = true;
    let inputs: HashSet<&str> = stream.params.iter().map(|p| p.name.as_str()).collect();
    let mut visit = |e: &Expr| {
        e.walk(&mut |node| match &node.kind {
            ExprKind::Call(..) => safe = false,
            ExprKind::Name(name) => {
                let input = inputs.contains(name.as_str());
                if matches!(
                    prog.resolve_name(name, input),
                    NameResolution::Input | NameResolution::Stream(_)
                ) {
                    safe = false;
                }
            }
            ExprKind::Block(body)
                if body.entries.iter().any(|e| matches!(e, Entry::Call { .. })) =>
            {
                safe = false
            }
            _ => {}
        });
    };
    for entry in &stream.entries {
        if let CScope::Range { lo, hi, .. } = &entry.scope {
            visit(lo);
            visit(hi);
        }
        visit(&entry.value);
    }
    safe
}

fn constant(prog: &Program, expr: &Expr) -> Option<Num> {
    let mut allowed = true;
    expr.walk(&mut |node| {
        if matches!(
            node.kind,
            ExprKind::Name(_)
                | ExprKind::Undefined
                | ExprKind::Call(..)
                | ExprKind::Block(_)
                | ExprKind::Path(..)
                | ExprKind::Error
        ) {
            allowed = false;
        }
    });
    if !allowed {
        return None;
    }
    let value = read::read(prog, expr, &Num::zero(), None).as_num()?;
    value.is_exact().then_some(value)
}

fn coverage(prog: &Program, scope: &CScope) -> Option<Coverage> {
    match scope {
        CScope::Catcher { .. } => Some(Coverage::Catcher),
        CScope::Range { lo, hi, .. } => {
            let lo = constant(prog, lo)?;
            let hi = constant(prog, hi)?;
            (lo.cmp_num(&hi) != Ordering::Greater).then_some(Coverage::Range(lo, hi))
        }
    }
}
