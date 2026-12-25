//! The syntax tree, as parsed. Every node keeps the byte range it came from.

use crate::num::Num;
use serde::Serialize;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Serialize)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

impl Span {
    pub fn new(start: usize, end: usize) -> Span {
        Span { start, end }
    }

    pub fn to(self, other: Span) -> Span {
        Span::new(self.start.min(other.start), self.end.max(other.end))
    }
}

/// A name as written, with any `_t` tags that followed it.
#[derive(Clone, Debug, PartialEq)]
pub struct Ident {
    pub name: String,
    pub span: Span,
    pub tags: Vec<Span>,
}

impl Ident {
    /// The name together with its tags.
    pub fn full_span(&self) -> Span {
        self.tags.last().map_or(self.span, |t| self.span.to(*t))
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct File {
    pub items: Vec<Item>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Item {
    Stream(StreamDef),
    Binding(Binding),
}

impl Item {
    pub fn name(&self) -> &Ident {
        match self {
            Item::Stream(s) => &s.name,
            Item::Binding(b) => &b.name,
        }
    }

    pub fn span(&self) -> Span {
        match self {
            Item::Stream(s) => s.span,
            Item::Binding(b) => b.span,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct StreamDef {
    pub name: Ident,
    pub params: Vec<Param>,
    pub body: Body,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Param {
    pub name: Ident,
}

impl Param {
    /// An input written with `_t` is an anchor.
    pub fn is_anchor(&self) -> bool {
        !self.name.tags.is_empty()
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Binding {
    pub name: Ident,
    pub value: Expr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Body {
    pub entries: Vec<Entry>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Entry {
    /// `[scope] : value`
    Scoped { scope: Scope, value: Expr, span: Span },
    /// `name: value`
    Keyed { name: Ident, value: Expr, span: Span },
    /// `name(args)`
    Call { name: Ident, args: Vec<Expr>, span: Span },
}

impl Entry {
    pub fn span(&self) -> Span {
        match self {
            Entry::Scoped { span, .. } | Entry::Keyed { span, .. } | Entry::Call { span, .. } => *span,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Scope {
    pub start: Option<Expr>,
    pub end: Option<Expr>,
    /// `[a]` has no arrow; every other form has one.
    pub arrow: bool,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Pow,
}

impl BinOp {
    pub fn symbol(self) -> &'static str {
        match self {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Pow => "^",
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ExprKind {
    Num(Num),
    Name(String),
    Inf,
    Undefined,
    Neg(Box<Expr>),
    Bin(BinOp, Box<Expr>, Box<Expr>),
    /// A call: callee, arguments.
    Call(Box<Expr>, Vec<Expr>),
    /// A value tagged with `_t`; the span of the tag is kept for diagnostics.
    Tag(Box<Expr>, Span),
    Paren(Box<Expr>),
    /// A block of keyed entries, `{ velocity: v }`.
    Block(Body),
    /// A path inside a value, `a => b`.
    Path(Box<Expr>, Box<Expr>),
    /// A placeholder left by a syntax error.
    Error,
}

impl Expr {
    pub fn new(kind: ExprKind, span: Span) -> Expr {
        Expr { kind, span }
    }

    /// The expression with parentheses and tags removed.
    pub fn strip(&self) -> &Expr {
        match &self.kind {
            ExprKind::Paren(e) | ExprKind::Tag(e, _) => e.strip(),
            _ => self,
        }
    }

    /// Calls `f` on this expression and every expression inside it.
    pub fn walk<'a>(&'a self, f: &mut dyn FnMut(&'a Expr)) {
        f(self);
        match &self.kind {
            ExprKind::Neg(e) | ExprKind::Paren(e) | ExprKind::Tag(e, _) => e.walk(f),
            ExprKind::Bin(_, a, b) | ExprKind::Path(a, b) => {
                a.walk(f);
                b.walk(f);
            }
            ExprKind::Call(c, args) => {
                c.walk(f);
                for a in args {
                    a.walk(f);
                }
            }
            ExprKind::Block(body) => body.walk(f),
            ExprKind::Num(_) | ExprKind::Name(_) | ExprKind::Inf | ExprKind::Undefined | ExprKind::Error => {}
        }
    }
}

impl Body {
    pub fn walk<'a>(&'a self, f: &mut dyn FnMut(&'a Expr)) {
        for e in &self.entries {
            match e {
                Entry::Scoped { scope, value, .. } => {
                    if let Some(s) = &scope.start {
                        s.walk(f);
                    }
                    if let Some(s) = &scope.end {
                        s.walk(f);
                    }
                    value.walk(f);
                }
                Entry::Keyed { value, .. } => value.walk(f),
                Entry::Call { args, .. } => {
                    for a in args {
                        a.walk(f);
                    }
                }
            }
        }
    }
}
