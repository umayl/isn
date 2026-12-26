//! The core: shorthands rewritten per README VII.C, names resolved, and the static rules of
//! README VII.B checked. Every later stage works on this form only.

use crate::ast::*;
use crate::diag::Diagnostic;
use std::collections::HashMap;

#[derive(Clone, Debug)]
pub struct Program {
    pub src: String,
    pub streams: Vec<Stream>,
    pub index: HashMap<String, usize>,
}

#[derive(Clone, Debug)]
pub struct Stream {
    pub name: String,
    pub name_span: Span,
    pub params: Vec<CParam>,
    pub entries: Vec<CEntry>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct CParam {
    pub name: String,
    pub anchor: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct CEntry {
    pub scope: CScope,
    /// A block literal here is merged per key with the blocks around it (README VII.D).
    pub value: Expr,
    pub span: Span,
}

impl CEntry {
    pub fn block(&self) -> Option<&Body> {
        match &self.value.kind {
            ExprKind::Block(b) => Some(b),
            _ => None,
        }
    }
}

#[derive(Clone, Debug)]
pub enum CScope {
    /// Both ends written: omitted ends are `-inf_t` and `inf_t`.
    Range { lo: Expr, hi: Expr, span: Span },
    /// `[undefined_t]`: covers only a coordinate that has no value.
    Catcher { span: Span },
}

impl CScope {
    pub fn span(&self) -> Span {
        match self {
            CScope::Range { span, .. } | CScope::Catcher { span } => *span,
        }
    }
}

pub const RESERVED: [&str; 0] = [];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum NameResolution {
    Reserved,
    Input,
    Stream(usize),
    Free,
}

impl Program {
    pub(crate) fn resolve_name(&self, name: &str, has_input: bool) -> NameResolution {
        if RESERVED.contains(&name) {
            NameResolution::Reserved
        } else if has_input {
            NameResolution::Input
        } else if let Some(&index) = self.index.get(name) {
            NameResolution::Stream(index)
        } else {
            NameResolution::Free
        }
    }

    pub fn stream(&self, name: &str) -> Option<&Stream> {
        self.index.get(name).map(|&i| &self.streams[i])
    }

    pub fn text(&self, span: Span) -> &str {
        &self.src[span.start..span.end]
    }

    /// Lowers a parsed file. Errors are returned; the program is still built from what was valid.
    pub fn lower(src: &str, file: &File) -> (Program, Vec<Diagnostic>) {
        let mut diags = Vec::new();
        let mut prog = Program { src: src.to_string(), streams: Vec::new(), index: HashMap::new() };
        for item in file.items.iter() {
            let name = item.name();
            check_definition_name(name, &mut diags);
            if let Some(&first) = prog.index.get(&name.name) {
                diags.push(
                    Diagnostic::error("defined-twice", format!("`{}` is defined twice", name.name))
                        .primary(name.span, "defined again here")
                        .secondary(prog.streams[first].name_span, "first defined here"),
                );
                continue;
            }
            let stream = match item {
                Item::Binding(b) => Stream {
                    name: b.name.name.clone(),
                    name_span: b.name.span,
                    params: Vec::new(),
                    entries: vec![CEntry {
                        scope: whole(b.name.span),
                        value: lower_value(&b.value, &mut diags),
                        span: b.span,
                    }],
                    span: b.span,
                },
                Item::Stream(s) => lower_stream(s, &mut diags),
            };
            prog.index.insert(stream.name.clone(), prog.streams.len());
            prog.streams.push(stream);
        }
        (prog, diags)
    }
}

fn check_definition_name(name: &Ident, diags: &mut Vec<Diagnostic>) {
    if !name.tags.is_empty() {
        diags.push(
            Diagnostic::error("tagged-definition", "a definition name takes no subscript")
                .primary(name.full_span(), format!("`{}` tagged with `_t`", name.name))
                .help(format!("a value at the point `{}` is written `[{}_t] : 1`", name.name, name.name)),
        );
    }
    if RESERVED.contains(&name.name.as_str()) {
        diags.push(
            Diagnostic::error("reserved-name", format!("`{}` is reserved and cannot be bound", name.name))
                .primary(name.span, "the position within a scope"),
        );
    }
}

fn whole(at: Span) -> CScope {
    let at = Span::new(at.start, at.start);
    let inf = Expr::new(ExprKind::Inf, at);
    let neg = Expr::new(ExprKind::Neg(Box::new(inf.clone())), at);
    CScope::Range { lo: neg, hi: inf, span: at }
}

fn lower_stream(s: &StreamDef, diags: &mut Vec<Diagnostic>) -> Stream {
    let mut params: Vec<CParam> = Vec::new();
    for p in &s.params {
        if RESERVED.contains(&p.name.name.as_str()) {
            diags.push(
                Diagnostic::error("reserved-name", format!("`{}` is reserved and cannot be bound", p.name.name))
                    .primary(p.name.span, "used as an input name"),
            );
        }
        if let Some(first) = params.iter().find(|q| q.name == p.name.name) {
            diags.push(
                Diagnostic::error("duplicate-input", format!("`{}` is an input twice", p.name.name))
                    .primary(p.name.span, "again here")
                    .secondary(first.span, "first here"),
            );
        }
        params.push(CParam { name: p.name.name.clone(), anchor: p.is_anchor(), span: p.name.full_span() });
    }
    let entries = s
        .body
        .entries
        .iter()
        .map(|e| match e {
            Entry::Scoped { scope, value, span } => {
                CEntry { scope: lower_scope(scope), value: lower_value(value, diags), span: *span }
            }
            Entry::Keyed { .. } | Entry::Call { .. } => {
                let child = lower_child(e, diags);
                let body = Body { entries: vec![child], span: e.span() };
                CEntry { scope: whole(e.span()), value: Expr::new(ExprKind::Block(body), e.span()), span: e.span() }
            }
        })
        .collect();
    Stream { name: s.name.name.clone(), name_span: s.name.span, params, entries, span: s.span }
}

fn lower_scope(s: &Scope) -> CScope {
    let catcher = |e: &Expr| matches!(e.strip().kind, ExprKind::Undefined);
    if !s.arrow {
        let a = s.start.as_ref().expect("the parser gives `[a]` a start");
        if catcher(a) {
            return CScope::Catcher { span: s.span };
        }
        return CScope::Range { lo: a.clone(), hi: a.clone(), span: s.span };
    }
    let lo_at = Span::new(s.span.start, s.span.start);
    let hi_at = Span::new(s.span.end, s.span.end);
    let inf = |at| Expr::new(ExprKind::Inf, at);
    let lo = s.start.clone().unwrap_or_else(|| Expr::new(ExprKind::Neg(Box::new(inf(lo_at))), lo_at));
    let hi = s.end.clone().unwrap_or_else(|| inf(hi_at));
    CScope::Range { lo: lower_value(&lo, &mut Vec::new()), hi: lower_value(&hi, &mut Vec::new()), span: s.span }
}

fn lower_child(e: &Entry, diags: &mut Vec<Diagnostic>) -> Entry {
    match e {
        Entry::Keyed { name, value, span } => {
            check_definition_name(name, diags);
            Entry::Keyed { name: name.clone(), value: lower_value(value, diags), span: *span }
        }
        Entry::Call { name, args, span } => Entry::Call {
            name: name.clone(),
            args: args.iter().map(|a| lower_value(a, diags)).collect(),
            span: *span,
        },
        Entry::Scoped { span, .. } => {
            diags.push(scoped_in_block(*span));
            e.clone()
        }
    }
}

fn scoped_in_block(span: Span) -> Diagnostic {
    Diagnostic::error("scoped-entry-in-block", "a block value holds only keyed entries")
        .primary(span, "a scoped entry inside a block")
        .help("write `name: value` or `name(inputs)`, or move the scope into the stream")
}

/// Rejects `a => b` in a value, and lowers nested blocks.
pub fn lower_value(e: &Expr, diags: &mut Vec<Diagnostic>) -> Expr {
    struct Lower<'d>(&'d mut Vec<Diagnostic>);
    impl Rebuild for Lower<'_> {
        fn entry(&mut self, e: &Entry) -> Option<Entry> {
            match e {
                Entry::Keyed { name, .. } => {
                    check_definition_name(name, self.0);
                    None
                }
                Entry::Call { .. } => None,
                Entry::Scoped { span, .. } => {
                    self.0.push(scoped_in_block(*span));
                    Some(e.clone())
                }
            }
        }

        fn node(&mut self, e: &Expr, kind: ExprKind) -> Expr {
            if matches!(kind, ExprKind::Path(..)) {
                self.0.push(
                    Diagnostic::error("arrow-in-value", "`⇒` marks a scope and belongs inside brackets")
                        .primary(e.span, "an arrow in a value")
                        .help("to change smoothly, pass the position in as an input: `dot(x) { [0ₜ ⇒ 2ₜ] : 0.6 + 0.2·x }`"),
                );
                return Expr::new(ExprKind::Error, e.span);
            }
            Expr::new(kind, e.span)
        }
    }
    rebuild(e, &mut Lower(diags))
}

/// Parses and lowers source text: the front end of README VII.E.
pub fn compile(src: &str) -> (Program, Vec<Diagnostic>) {
    let parsed = crate::parse::parse(src);
    let (prog, mut diags) = Program::lower(src, &parsed.file);
    let parsed_clean = parsed.diags.is_empty();
    let lowering_clean = diags.is_empty();
    let mut all = parsed.diags;
    all.append(&mut diags);
    if parsed_clean && lowering_clean {
        all.append(&mut crate::check::likely_typos(&prog));
    }
    (prog, all)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn messages(src: &str) -> Vec<String> {
        compile(src).1.into_iter().map(|d| d.message).collect()
    }

    #[test]
    fn a_tagged_definition_name_is_an_error() {
        assert_eq!(messages("mark() {\n    x_t: 1,\n}\n"), ["a definition name takes no subscript"]);
        assert_eq!(messages("x_t: 1\n"), ["a definition name takes no subscript"]);
    }

    #[test]
    fn reserved_names() {
        assert!(messages("t: 1\n").is_empty());
        assert!(messages("f(t) {\n    [=>] : t,\n}\n").is_empty());
        assert!(messages("f(progress) {\n    [=>] : progress,\n}\n").is_empty());
    }

    #[test]
    fn an_arrow_in_a_value_is_an_error() {
        assert_eq!(messages("f() {\n    [0_t => 2_t] : 1 => 2,\n}\n"), ["`⇒` marks a scope and belongs inside brackets"]);
        assert!(messages("dot(x) {\n    [0_t => 2_t] : 0.6 + 0.2*x,\n}\n").is_empty());
    }

    #[test]
    fn a_block_holds_only_keyed_entries() {
        assert_eq!(messages("s() {\n    [=>] : { [0_t] : 1 },\n}\n"), ["a block value holds only keyed entries"]);
    }

    #[test]
    fn likely_typos_warn_for_free_names_but_not_bound_names_natives_or_declarations() {
        let (_, diags) = compile("falling: -9.8\ns() {\n [=>] : fallng,\n}\n");
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code, "likely-typo");
        assert_eq!(diags[0].severity, crate::diag::Severity::Warning);
        assert!(diags[0].fixes.is_empty());

        let (_, diags) = compile("falling: -9.8\ns(fallng) {\n [=>] : fallng,\n}\n");
        assert!(diags.is_empty());

        let (_, diags) = compile("falling: -9.8\ns() {\n [=>] : { fallng: 1 },\n}\n");
        assert!(diags.is_empty());

        let (_, diags) = compile("s() {\n [=>] : sqrt(2),\n}\n");
        assert!(diags.is_empty());

        let (_, diags) = compile("a: 1\nzzz() {\n [=>] : b,\n}\n");
        assert_eq!(diags.len(), 1, "{diags:?}");
        assert_eq!(diags[0].code, "likely-typo");
    }

    #[test]
    fn likely_typos_use_visible_names_and_do_not_report_ambiguity() {
        let (_, diags) = compile("s() {\n [=>] : { ax: 1 },\n [=>] : ay,\n}\n");
        assert!(diags.is_empty());

        let (_, diags) = compile("cat: 1\nbat: 1\ns() {\n [=>] : hat,\n}\n");
        assert!(diags.is_empty());

        let (_, diags) = compile("s(falling) {\n [=>] : fallng,\n}\n");
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code, "likely-typo");

        let (_, diags) = compile("x: 1\ns() {\n [=>] : { sx: 1 },\n}\n");
        assert!(diags.is_empty());

        let (_, diags) = compile("x() {\n [=>] : 1,\n}\ns(x) {\n [=>] : xz,\n}\n");
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code, "likely-typo");
        assert!(diags[0].message.contains("`x`"));
    }

    #[test]
    fn likely_typos_do_not_have_a_minimum_name_length() {
        let (_, diags) = compile("bb: 1\nzz() {\n [=>] : b,\n}\n");
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code, "likely-typo");
    }

    #[test]
    fn likely_typos_are_suppressed_when_source_has_errors() {
        let (_, diags) = compile("fallng: 1\nbad ?\n");
        assert!(!diags.iter().any(|d| d.code == "likely-typo"));

        let (_, diags) = compile("x() {\n [=>] : 2v,\n}\n");
        assert!(diags.iter().any(|d| d.code == "juxtaposition"));
        assert!(!diags.iter().any(|d| d.code == "likely-typo"));
    }

    #[test]
    fn the_catcher_is_its_own_scope() {
        let (p, d) = compile("y() {\n    [undefined_t] : 1,\n    [undefined_t => undefined_t] : 2,\n}\n");
        assert!(d.is_empty());
        let e = &p.stream("y").unwrap().entries;
        assert!(matches!(e[0].scope, CScope::Catcher { .. }));
        assert!(matches!(e[1].scope, CScope::Range { .. }));
    }

    #[test]
    fn body_shorthands_become_whole_axis_blocks() {
        let (p, d) = compile("b() {\n    mass: empty,\n    velocity(0_t, v),\n}\n");
        assert!(d.iter().all(|diagnostic| {
            diagnostic.severity == crate::diag::Severity::Warning
                && diagnostic.code == "likely-typo"
        }));
        assert!(p.stream("b").unwrap().entries.iter().all(|e| e.block().is_some()));
    }
}
