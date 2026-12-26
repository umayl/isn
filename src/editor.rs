//! Editor answers from the same name resolution and reader as ordinary queries.

use crate::api::{Diagnostic, Model, Origin, Reading, Severity, Span, Value};
use crate::ast::{Body, Entry, Expr, ExprKind, Item, Param, Span as RawSpan};
use crate::desugar::NameResolution;
use crate::read::Observe;
use serde::{Deserialize, Serialize};

/// A zero-based UTF-16 position in the source.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Position {
    pub line: usize,
    pub character: usize,
}

/// A source position, a coordinate, and optionally the enclosing stream instance.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HoverRequest {
    pub line: usize,
    pub character: usize,
    pub at: String,
    #[serde(default)]
    pub query: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Hover {
    pub range: Span,
    pub reading: Reading,
    pub display: String,
    /// The unique winning source declaration, when the reader establishes one.
    pub definition: Option<Span>,
}

struct Target {
    range: RawSpan,
    lexical: Option<RawSpan>,
    owner: String,
    has_inputs: bool,
    observe: Option<Observe>,
}

fn contains(span: RawSpan, at: usize) -> bool {
    span.start <= at && at < span.end
}

fn resolved(model: &Model, params: &[Param], name: &str) -> Option<RawSpan> {
    let input = params.iter().find(|p| p.name.name == name);
    match model.program().resolve_name(name, input.is_some()) {
        NameResolution::Input => input.map(|p| p.name.full_span()),
        NameResolution::Stream(i) => Some(model.program().streams[i].name_span),
        NameResolution::Reserved | NameResolution::Free => None,
    }
}

fn consider(slot: &mut Option<(u8, Target)>, priority: u8, target: Target) {
    if slot.as_ref().is_none_or(|(p, _)| priority > *p) {
        *slot = Some((priority, target));
    }
}

fn inspect_entry(
    model: &Model, entry: &Entry, params: &[Param], owner: &str, at: usize, slot: &mut Option<(u8, Target)>,
) {
    match entry {
        Entry::Keyed { name, span, .. } if contains(name.full_span(), at) => consider(slot, 4, Target {
            range: name.full_span(), lexical: Some(name.full_span()), owner: owner.into(),
            has_inputs: !params.is_empty(), observe: Some(Observe::Child(*span)),
        }),
        Entry::Call { name, span, .. } if contains(name.full_span(), at) => consider(slot, 4, Target {
            range: name.full_span(), lexical: resolved(model, params, &name.name), owner: owner.into(),
            has_inputs: !params.is_empty(), observe: Some(Observe::Child(*span)),
        }),
        _ => {}
    }
}

fn inspect_node(
    model: &Model, e: &Expr, params: &[Param], owner: &str, at: usize, slot: &mut Option<(u8, Target)>,
) {
    let candidate = match &e.kind {
        ExprKind::Name(name) if contains(e.span, at) => Some((1, e.span, name, e.span)),
        ExprKind::Tag(inner, _) if contains(e.span, at) => match &inner.strip().kind {
            ExprKind::Name(name) => Some((2, e.span, name, e.span)),
            _ => None,
        },
        ExprKind::Call(callee, _) if contains(callee.span, at) => match &callee.kind {
            ExprKind::Name(name) => Some((3, callee.span, name, e.span)),
            _ => None,
        },
        _ => None,
    };
    if let Some((priority, range, name, expression)) = candidate {
        consider(slot, priority, Target {
            range, lexical: resolved(model, params, name), owner: owner.into(),
            has_inputs: !params.is_empty(), observe: Some(Observe::Expression(expression)),
        });
    }
    if let ExprKind::Block(body) = &e.kind {
        for entry in &body.entries {
            inspect_entry(model, entry, params, owner, at, slot);
        }
    }
}

fn inspect_body(
    model: &Model, body: &Body, params: &[Param], owner: &str, at: usize, slot: &mut Option<(u8, Target)>,
) {
    for entry in &body.entries {
        inspect_entry(model, entry, params, owner, at, slot);
    }
    body.walk(&mut |e| inspect_node(model, e, params, owner, at, slot));
}

fn target(model: &Model, at: usize) -> Option<Target> {
    let parsed = crate::parse::parse(model.source());
    let mut slot = None;
    for item in &parsed.file.items {
        if !contains(item.span(), at) {
            continue;
        }
        let name = item.name();
        let params = match item {
            Item::Stream(s) => s.params.as_slice(),
            Item::Binding(_) => &[],
        };
        if contains(name.full_span(), at) {
            consider(&mut slot, 6, Target {
                range: name.full_span(), lexical: Some(name.span), owner: name.name.clone(),
                has_inputs: !params.is_empty(), observe: None,
            });
        }
        for param in params {
            if contains(param.name.full_span(), at) {
                consider(&mut slot, 5, Target {
                    range: param.name.full_span(), lexical: Some(param.name.full_span()), owner: name.name.clone(),
                    has_inputs: !params.is_empty(), observe: Some(Observe::Input(param.name.full_span())),
                });
            }
        }
        match item {
            Item::Stream(s) => inspect_body(model, &s.body, params, &name.name, at, &mut slot),
            Item::Binding(b) => b.value.walk(&mut |e| inspect_node(model, e, params, &name.name, at, &mut slot)),
        }
    }
    slot.map(|(_, target)| target)
}

fn valid(model: &Model) -> bool {
    !model.diagnostics().iter().any(|d| d.severity == Severity::Error)
}

fn undefined_entry(model: &Model, from: Span) -> Option<Span> {
    let parsed = crate::parse::parse(model.source());
    let mut smallest: Option<RawSpan> = None;
    let mut consider = |span: RawSpan| {
        if span.start <= from.start && from.end <= span.end
            && smallest.is_none_or(|old| span.end - span.start < old.end - old.start)
        {
            smallest = Some(span);
        }
    };
    for item in &parsed.file.items {
        match item {
            Item::Binding(binding) => {
                consider(binding.span);
                binding.value.walk(&mut |expr| {
                    if let ExprKind::Block(body) = &expr.kind {
                        for entry in &body.entries {
                            consider(entry.span());
                        }
                    }
                });
            }
            Item::Stream(stream) => {
                for entry in &stream.body.entries {
                    consider(entry.span());
                }
                stream.body.walk(&mut |expr| {
                    if let ExprKind::Block(body) = &expr.kind {
                        for entry in &body.entries {
                            consider(entry.span());
                        }
                    }
                });
            }
        }
    }
    smallest.map(|span| model.source_span(span))
}

fn winning_definition(model: &Model, reading: &Reading) -> Option<Span> {
    match reading {
        Reading::Value { value: Value::Number(_) | Value::Expression(_), from: Some(span) }
            if span.origin == Origin::Source => Some(*span),
        Reading::Undefined { from } if from.origin == Origin::Source => undefined_entry(model, *from),
        Reading::Cases { cases } => {
            let mut winners = cases.iter().map(|case| winning_definition(model, &case.reading));
            let first = winners.next()??;
            winners.all(|winner| winner == Some(first)).then_some(first)
        }
        _ => None,
    }
}

/// Only a name or a call of the enclosing stream identifies its instance.
fn selects(query: &str, name: &str) -> bool {
    let (expr, diags) = crate::parse::parse_value(query);
    if !diags.is_empty() {
        return false;
    }
    match &expr.strip().kind {
        ExprKind::Name(n) => n == name,
        ExprKind::Call(callee, _) => matches!(&callee.kind, ExprKind::Name(n) if n == name),
        _ => false,
    }
}

pub(crate) fn definition(model: &Model, position: &Position) -> Option<Span> {
    if !valid(model) {
        return None;
    }
    let at = model.source_offset(position.line, position.character)?;
    target(model, at)?.lexical.map(|span| model.source_span(span))
}

pub(crate) fn hover(
    model: &Model, request: &HoverRequest, budget: Option<u64>, diagnostics: &mut Vec<Diagnostic>,
) -> Option<Hover> {
    if !valid(model) {
        return None;
    }
    let at = model.source_offset(request.line, request.character)?;
    let selected = target(model, at)?;
    let text = request.query.as_deref().unwrap_or(&selected.owner);
    if request.query.is_none() && selected.has_inputs {
        return None;
    }
    let query = match model.query(text) {
        Ok(q) => q,
        Err(ds) => {
            diagnostics.extend(ds);
            return None;
        }
    };
    if !selects(text, &selected.owner) {
        return None;
    }
    let coordinate = match model.coordinate(&request.at, budget) {
        Ok(c) => c,
        Err(ds) => {
            diagnostics.extend(ds);
            return None;
        }
    };
    let (reading, display) = match selected.observe {
        Some(target) => query.observe(&coordinate, budget, target)?,
        None => query.read_with_display(&coordinate, budget),
    };
    let definition = winning_definition(model, &reading);
    Some(Hover { range: model.source_span(selected.range), reading, display, definition })
}
