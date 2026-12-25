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

/// An expression. Cloning, dropping and walking use a work list rather than recursion, so the
/// depth of an expression is bounded by memory, not by the call stack.
#[derive(Debug, PartialEq)]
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
    /// Operators of one precedence, `a + b - c` or `a * b / c`, kept flat so that a long chain is
    /// not a deep tree. It reads left to right, as `(a + b) - c`, with the same spans.
    Chain(Box<Expr>, Vec<Link>),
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

/// One step of a chain: the operator, its right operand, and the span of the chain up to and
/// including that operand.
#[derive(Clone, Debug, PartialEq)]
pub struct Link {
    pub op: BinOp,
    pub rhs: Expr,
    pub span: Span,
}

impl Expr {
    pub fn new(kind: ExprKind, span: Span) -> Expr {
        Expr { kind, span }
    }

    /// `first`, then each link, read left to right; `first` alone when there are no links.
    pub fn chain(first: Expr, links: Vec<Link>) -> Expr {
        match links.last() {
            Some(last) => {
                let span = last.span;
                Expr::new(ExprKind::Chain(Box::new(first), links), span)
            }
            None => first,
        }
    }

    /// The expression with parentheses and tags removed.
    pub fn strip(&self) -> &Expr {
        let mut e = self;
        while let ExprKind::Paren(x) | ExprKind::Tag(x, _) = &e.kind {
            e = x;
        }
        e
    }

    fn is_leaf(&self) -> bool {
        matches!(self.kind, ExprKind::Num(_) | ExprKind::Name(_) | ExprKind::Inf | ExprKind::Undefined | ExprKind::Error)
    }

    /// Pushes the expressions directly inside this one, last first, so they pop in order.
    fn push_children<'a>(&'a self, todo: &mut Vec<&'a Expr>) {
        match &self.kind {
            ExprKind::Neg(e) | ExprKind::Paren(e) | ExprKind::Tag(e, _) => todo.push(e),
            ExprKind::Bin(_, a, b) | ExprKind::Path(a, b) => todo.extend([&**b, &**a]),
            ExprKind::Chain(first, links) => {
                todo.extend(links.iter().rev().map(|l| &l.rhs));
                todo.push(first);
            }
            ExprKind::Call(c, args) => {
                todo.extend(args.iter().rev());
                todo.push(c);
            }
            ExprKind::Block(body) => body.push_children(todo),
            ExprKind::Num(_) | ExprKind::Name(_) | ExprKind::Inf | ExprKind::Undefined | ExprKind::Error => {}
        }
    }

    /// Calls `f` on this expression and every expression inside it, outer first, left to right.
    pub fn walk<'a>(&'a self, f: &mut dyn FnMut(&'a Expr)) {
        walk_from(vec![self], f);
    }
}

fn walk_from<'a>(mut todo: Vec<&'a Expr>, f: &mut dyn FnMut(&'a Expr)) {
    while let Some(e) = todo.pop() {
        f(e);
        e.push_children(&mut todo);
    }
}

impl Entry {
    /// Pushes the expressions of this entry, last first.
    fn push_children<'a>(&'a self, todo: &mut Vec<&'a Expr>) {
        match self {
            Entry::Scoped { scope, value, .. } => {
                todo.push(value);
                todo.extend(scope.end.iter());
                todo.extend(scope.start.iter());
            }
            Entry::Keyed { value, .. } => todo.push(value),
            Entry::Call { args, .. } => todo.extend(args.iter().rev()),
        }
    }
}

impl Body {
    fn push_children<'a>(&'a self, todo: &mut Vec<&'a Expr>) {
        for e in self.entries.iter().rev() {
            e.push_children(todo);
        }
    }

    pub fn walk<'a>(&'a self, f: &mut dyn FnMut(&'a Expr)) {
        let mut todo = Vec::new();
        self.push_children(&mut todo);
        walk_from(todo, f);
    }
}

impl Drop for Expr {
    fn drop(&mut self) {
        if self.is_leaf() {
            return;
        }
        let mut todo = Vec::new();
        take_children(&mut self.kind, &mut todo);
        while let Some(mut e) = todo.pop() {
            take_children(&mut e.kind, &mut todo);
        }
    }
}

/// Moves the expressions directly inside `kind` to `out`, leaving `kind` with none.
fn take_children(kind: &mut ExprKind, out: &mut Vec<Expr>) {
    match std::mem::replace(kind, ExprKind::Error) {
        ExprKind::Neg(e) | ExprKind::Paren(e) | ExprKind::Tag(e, _) => out.push(*e),
        ExprKind::Bin(_, a, b) | ExprKind::Path(a, b) => out.extend([*a, *b]),
        ExprKind::Chain(first, links) => {
            out.push(*first);
            out.extend(links.into_iter().map(|l| l.rhs));
        }
        ExprKind::Call(c, args) => {
            out.push(*c);
            out.extend(args);
        }
        ExprKind::Block(body) => {
            for e in body.entries {
                match e {
                    Entry::Scoped { scope, value, .. } => {
                        out.extend(scope.start);
                        out.extend(scope.end);
                        out.push(value);
                    }
                    Entry::Keyed { value, .. } => out.push(value),
                    Entry::Call { args, .. } => out.extend(args),
                }
            }
        }
        ExprKind::Num(_) | ExprKind::Name(_) | ExprKind::Inf | ExprKind::Undefined | ExprKind::Error => {}
    }
}

impl Clone for Expr {
    fn clone(&self) -> Expr {
        struct Same;
        impl Rebuild for Same {}
        rebuild(self, &mut Same)
    }
}

/// A rebuild of an expression, done by [`rebuild`].
pub(crate) trait Rebuild {
    /// Sees an entry of a block before its values are rebuilt; a replacement is kept as it is.
    fn entry(&mut self, _e: &Entry) -> Option<Entry> {
        None
    }

    /// Builds a node from the original and its kind with the children rebuilt.
    fn node(&mut self, e: &Expr, kind: ExprKind) -> Expr {
        Expr::new(kind, e.span)
    }
}

/// Rebuilds an expression bottom up from a work list. Nodes are visited outer first and left to
/// right, as a recursive rebuild would visit them.
pub(crate) fn rebuild(root: &Expr, r: &mut impl Rebuild) -> Expr {
    enum Task<'a> {
        Visit(&'a Expr),
        Build(&'a Expr),
        Entry(&'a Entry),
        Finish(&'a Entry),
    }
    let mut tasks = vec![Task::Visit(root)];
    let mut exprs: Vec<Expr> = Vec::new();
    let mut entries: Vec<Entry> = Vec::new();
    let mut kids = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::Visit(e) => {
                let leaf = match &e.kind {
                    ExprKind::Num(n) => ExprKind::Num(n.clone()),
                    ExprKind::Name(n) => ExprKind::Name(n.clone()),
                    ExprKind::Inf => ExprKind::Inf,
                    ExprKind::Undefined => ExprKind::Undefined,
                    ExprKind::Error => ExprKind::Error,
                    ExprKind::Block(body) => {
                        tasks.push(Task::Build(e));
                        tasks.extend(body.entries.iter().rev().map(Task::Entry));
                        continue;
                    }
                    _ => {
                        tasks.push(Task::Build(e));
                        e.push_children(&mut kids);
                        tasks.extend(kids.drain(..).map(Task::Visit));
                        continue;
                    }
                };
                exprs.push(r.node(e, leaf));
            }
            Task::Build(e) => {
                let mut pop = || exprs.pop().expect("each child is rebuilt before its parent");
                let kind = match &e.kind {
                    ExprKind::Neg(_) => ExprKind::Neg(Box::new(pop())),
                    ExprKind::Paren(_) => ExprKind::Paren(Box::new(pop())),
                    ExprKind::Tag(_, t) => ExprKind::Tag(Box::new(pop()), *t),
                    ExprKind::Bin(op, _, _) => {
                        let b = pop();
                        ExprKind::Bin(*op, Box::new(pop()), Box::new(b))
                    }
                    ExprKind::Path(_, _) => {
                        let b = pop();
                        ExprKind::Path(Box::new(pop()), Box::new(b))
                    }
                    ExprKind::Chain(_, links) => {
                        let rhs = exprs.drain(exprs.len() - links.len()..);
                        let links = links.iter().zip(rhs).map(|(l, rhs)| Link { op: l.op, rhs, span: l.span }).collect();
                        ExprKind::Chain(Box::new(exprs.pop().expect("a chain has a first operand")), links)
                    }
                    ExprKind::Call(_, args) => {
                        let args = exprs.drain(exprs.len() - args.len()..).collect();
                        ExprKind::Call(Box::new(exprs.pop().expect("a call has a callee")), args)
                    }
                    ExprKind::Block(body) => ExprKind::Block(Body {
                        entries: entries.drain(entries.len() - body.entries.len()..).collect(),
                        span: body.span,
                    }),
                    ExprKind::Num(_) | ExprKind::Name(_) | ExprKind::Inf | ExprKind::Undefined | ExprKind::Error => {
                        unreachable!("a leaf is built when it is visited")
                    }
                };
                exprs.push(r.node(e, kind));
            }
            Task::Entry(en) => match r.entry(en) {
                Some(done) => entries.push(done),
                None => {
                    tasks.push(Task::Finish(en));
                    en.push_children(&mut kids);
                    tasks.extend(kids.drain(..).map(Task::Visit));
                }
            },
            Task::Finish(en) => {
                let built = match en {
                    Entry::Scoped { scope, span, .. } => {
                        let value = exprs.pop().expect("a scoped entry has a value");
                        let end = scope.end.as_ref().map(|_| exprs.pop().expect("the end was rebuilt"));
                        let start = scope.start.as_ref().map(|_| exprs.pop().expect("the start was rebuilt"));
                        let scope = Scope { start, end, arrow: scope.arrow, span: scope.span };
                        Entry::Scoped { scope, value, span: *span }
                    }
                    Entry::Keyed { name, span, .. } => {
                        Entry::Keyed { name: name.clone(), value: exprs.pop().expect("a keyed entry has a value"), span: *span }
                    }
                    Entry::Call { name, args, span } => {
                        let args = exprs.drain(exprs.len() - args.len()..).collect();
                        Entry::Call { name: name.clone(), args, span: *span }
                    }
                };
                entries.push(built);
            }
        }
    }
    exprs.pop().expect("the root is rebuilt last")
}
