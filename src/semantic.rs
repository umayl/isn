//! Semantic tokens from parsed source and the reader's name resolution.

use crate::ast::{Body, Entry, Expr, ExprKind, Item, Param, Span};
use crate::desugar::{NameResolution, Program};
use crate::lex::Tok;
use crate::read::{is_native_call, is_native_name};
use serde::Serialize;
use std::collections::HashSet;

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Position {
    pub line: usize,
    pub character: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Range {
    pub start: Position,
    pub end: Position,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SemanticToken {
    pub kind: &'static str,
    pub modifiers: Vec<&'static str>,
    pub span: Range,
}

struct RawToken {
    kind: &'static str,
    modifiers: Vec<&'static str>,
    span: Span,
}

enum Task<'a> {
    Body(&'a Body),
    Entry(&'a Entry),
    Expr(&'a Expr),
    Callee(&'a Expr, usize),
}

pub(crate) fn tokens(prog: &Program) -> Vec<SemanticToken> {
    let file = crate::parse::parse(&prog.src).file;
    let starts = crate::diag::line_starts(&prog.src);
    let position = |offset: usize| {
        let line = starts.partition_point(|&start| start <= offset) - 1;
        Position {
            line,
            character: prog.src[starts[line]..offset].encode_utf16().count(),
        }
    };
    let mut out = Vec::new();
    for item in &file.items {
        let name = item.name();
        out.push(RawToken {
            kind: "stream",
            modifiers: vec!["declaration"],
            span: name.span,
        });
        // A duplicate definition is not lowered, so its body has no reader resolution.
        if !prog
            .stream(&name.name)
            .is_some_and(|s| s.name_span == name.span)
        {
            continue;
        }
        match item {
            Item::Stream(s) => {
                for param in &s.params {
                    out.push(RawToken {
                        kind: if param.is_anchor() {
                            "anchor"
                        } else {
                            "valueInput"
                        },
                        modifiers: vec!["declaration"],
                        span: param.name.span,
                    });
                }
                walk(prog, &s.params, vec![Task::Body(&s.body)], &mut out);
            }
            Item::Binding(b) => walk(prog, &[], vec![Task::Expr(&b.value)], &mut out),
        }
    }
    let mut dead: Vec<Span> = crate::check::never_winning_entries(prog)
        .into_iter()
        .map(|p| p.entry)
        .collect();
    dead.sort_by_key(|s| s.start);
    let is_dead = |span: Span| {
        let i = dead.partition_point(|s| s.start <= span.start);
        i > 0 && span.end <= dead[i - 1].end
    };
    for token in &mut out {
        if is_dead(token.span) {
            token.modifiers.push("neverWins");
        }
    }
    if !dead.is_empty() {
        let existing: HashSet<Span> = out.iter().map(|t| t.span).collect();
        for token in crate::lex::lex(&prog.src).0 {
            if !is_dead(token.span) || existing.contains(&token.span) {
                continue;
            }
            let kind = match token.kind {
                Tok::Num => "number",
                Tok::Inf | Tok::Undefined => "keyword",
                Tok::Name | Tok::Eof => continue,
                _ => "operator",
            };
            out.push(RawToken {
                kind,
                modifiers: vec!["neverWins"],
                span: token.span,
            });
        }
    }
    out.sort_by_key(|t| (t.span.start, t.span.end));
    out.into_iter()
        .filter(|t| t.span.start < t.span.end && t.span.end <= prog.src.len())
        .map(|t| SemanticToken {
            kind: t.kind,
            modifiers: t.modifiers,
            span: Range {
                start: position(t.span.start),
                end: position(t.span.end),
            },
        })
        .collect()
}

fn name_token(
    prog: &Program,
    params: &[Param],
    name: &str,
    span: Span,
    call_arity: Option<usize>,
) -> RawToken {
    let param = params.iter().find(|p| p.name.name == name);
    let resolution = prog.resolve_name(name, param.is_some());
    let kind = match resolution {
        NameResolution::Reserved => "builtin",
        NameResolution::Input => {
            if param.expect("resolved input").is_anchor() {
                "anchor"
            } else {
                "valueInput"
            }
        }
        NameResolution::Stream(_) => "stream",
        NameResolution::Free if call_arity.is_some_and(|arity| is_native_call(name, arity)) => {
            "native"
        }
        NameResolution::Free => "freeName",
    };
    let mut modifiers = Vec::new();
    if is_native_name(name)
        && matches!(
            resolution,
            NameResolution::Input | NameResolution::Stream(_)
        )
    {
        modifiers.push("shadowedNative");
    }
    RawToken {
        kind,
        modifiers,
        span,
    }
}

fn walk<'a>(prog: &Program, params: &[Param], mut todo: Vec<Task<'a>>, out: &mut Vec<RawToken>) {
    while let Some(task) = todo.pop() {
        match task {
            Task::Body(body) => todo.extend(body.entries.iter().map(Task::Entry)),
            Task::Entry(entry) => match entry {
                Entry::Scoped { scope, value, .. } => {
                    todo.extend(scope.start.iter().map(Task::Expr));
                    todo.extend(scope.end.iter().map(Task::Expr));
                    todo.push(Task::Expr(value));
                }
                Entry::Keyed { name, value, .. } => {
                    out.push(RawToken {
                        kind: "blockKey",
                        modifiers: vec!["declaration"],
                        span: name.span,
                    });
                    todo.push(Task::Expr(value));
                }
                Entry::Call { name, args, .. } => {
                    let mut token =
                        name_token(prog, params, &name.name, name.span, Some(args.len()));
                    token.modifiers.push("blockKey");
                    out.push(token);
                    todo.extend(args.iter().map(Task::Expr));
                }
            },
            Task::Callee(e, arity) => {
                if let ExprKind::Name(name) = &e.kind {
                    out.push(name_token(prog, params, name, e.span, Some(arity)));
                }
            }
            Task::Expr(e) => match &e.kind {
                ExprKind::Name(name) => out.push(name_token(prog, params, name, e.span, None)),
                ExprKind::Undefined => out.push(RawToken {
                    kind: "undefined",
                    modifiers: vec![],
                    span: e.span,
                }),
                ExprKind::Neg(x) | ExprKind::Paren(x) | ExprKind::Tag(x, _) => {
                    todo.push(Task::Expr(x))
                }
                ExprKind::Bin(_, a, b) | ExprKind::Path(a, b) => {
                    todo.push(Task::Expr(a));
                    todo.push(Task::Expr(b));
                }
                ExprKind::Chain(first, links) => {
                    todo.push(Task::Expr(first));
                    todo.extend(links.iter().map(|link| Task::Expr(&link.rhs)));
                }
                ExprKind::Call(callee, args) => {
                    todo.push(Task::Callee(callee, args.len()));
                    todo.extend(args.iter().map(Task::Expr));
                }
                ExprKind::Block(body) => todo.push(Task::Body(body)),
                ExprKind::Num(_) | ExprKind::Inf | ExprKind::Error => {}
            },
        }
    }
}
