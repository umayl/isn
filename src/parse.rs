//! The parser: tokens to a syntax tree, following isn.ebnf, with the layout rules of README VII.B.

use crate::ast::*;
use crate::diag::Diagnostic;
use crate::lex::{Tok, Token, lex};
use crate::num::Num;

pub struct Parsed {
    pub file: File,
    pub diags: Vec<Diagnostic>,
}

/// Parses a whole file. Syntax errors are reported, and parsing continues after each one.
pub fn parse(src: &str) -> Parsed {
    let (toks, mut diags) = lex(src);
    let mut p = Parser { src, toks, pos: 0, diags: Vec::new(), nl_stop: false, depth: 0 };
    let file = p.file();
    diags.append(&mut p.diags);
    Parsed { file, diags }
}

/// Parses a single value, such as the expression given to `isn read`.
pub fn parse_value(src: &str) -> (Expr, Vec<Diagnostic>) {
    let (toks, mut diags) = lex(src);
    let mut p = Parser { src, toks, pos: 0, diags: Vec::new(), nl_stop: false, depth: 0 };
    let e = p.value();
    if p.kind() != Tok::Eof {
        let t = p.tok().clone();
        p.diags.push(
            Diagnostic::error("syntax", format!("expected the end of the value, found {}", t.kind.describe()))
                .primary(t.span, "unexpected"),
        );
    }
    diags.append(&mut p.diags);
    (e, diags)
}

struct Parser<'a> {
    src: &'a str,
    toks: Vec<Token>,
    pos: usize,
    diags: Vec<Diagnostic>,
    /// Inside a top-level binding, a line break outside brackets ends the value.
    nl_stop: bool,
    depth: usize,
}

impl<'a> Parser<'a> {
    fn tok(&self) -> &Token {
        &self.toks[self.pos]
    }

    fn kind(&self) -> Tok {
        self.toks[self.pos].kind
    }

    fn prev_end(&self) -> usize {
        if self.pos == 0 { 0 } else { self.toks[self.pos - 1].span.end }
    }

    fn bump(&mut self) -> Token {
        let t = self.toks[self.pos].clone();
        if t.kind != Tok::Eof {
            self.pos += 1;
        }
        match t.kind {
            Tok::LParen | Tok::LBrack | Tok::LBrace => self.depth += 1,
            Tok::RParen | Tok::RBrack | Tok::RBrace => self.depth = self.depth.saturating_sub(1),
            _ => {}
        }
        t
    }

    /// A line break here ends the current top-level binding.
    fn layout_stop(&self) -> bool {
        self.nl_stop && self.depth == 0 && self.tok().nl_before
    }

    fn at(&self, k: Tok) -> bool {
        self.kind() == k && !self.layout_stop()
    }

    fn eat(&mut self, k: Tok) -> bool {
        if self.at(k) {
            self.bump();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, k: Tok, what: &str) -> bool {
        if self.eat(k) {
            return true;
        }
        let t = self.tok().clone();
        self.diags.push(
            Diagnostic::error("syntax", format!("expected {}, found {}", k.describe(), t.kind.describe()))
                .primary(t.span, format!("expected {} {what}", k.describe())),
        );
        false
    }

    fn text(&self, span: Span) -> &'a str {
        &self.src[span.start..span.end]
    }

    // ---- items ----

    fn file(&mut self) -> File {
        let mut items = Vec::new();
        while self.kind() != Tok::Eof {
            let before = self.pos;
            if let Some(item) = self.item() {
                items.push(item);
            }
            if self.pos == before {
                self.bump();
            }
        }
        File { items }
    }

    fn ident(&mut self) -> Option<Ident> {
        if self.kind() != Tok::Name {
            return None;
        }
        let t = self.bump();
        let mut tags = Vec::new();
        while self.kind() == Tok::Tag {
            tags.push(self.bump().span);
        }
        Some(Ident { name: t.text, span: t.span, tags })
    }

    fn item(&mut self) -> Option<Item> {
        let start = self.tok().span.start;
        let Some(name) = self.ident() else {
            let t = self.tok().clone();
            self.diags.push(
                Diagnostic::error("syntax", format!("expected a definition, found {}", t.kind.describe()))
                    .primary(t.span, "a file holds streams `name(inputs) { … }` and bindings `name: value`"),
            );
            self.skip_to_next_item();
            return None;
        };
        match self.kind() {
            Tok::LParen | Tok::LBrace => {
                let params = if self.kind() == Tok::LParen { self.params() } else { Vec::new() };
                if self.kind() == Tok::Colon {
                    // `f(x): v` is `f(x) { [⇒] : v }`, as `g: v` is `g { [⇒] : v }`.
                    let colon = self.bump().span;
                    let value = self.line_value();
                    let span = Span::new(start, self.prev_end());
                    let body_span = Span::new(colon.start, span.end);
                    let scope = Scope { start: None, end: None, arrow: true, span: colon };
                    let entry = Entry::Scoped { scope, value, span: body_span };
                    let body = Body { entries: vec![entry], span: body_span };
                    return Some(Item::Stream(StreamDef { name, params, body, span }));
                }
                if self.kind() != Tok::LBrace {
                    let t = self.tok().clone();
                    self.diags.push(
                        Diagnostic::error("syntax", format!("expected `{{`, found {}", t.kind.describe()))
                            .primary(t.span, "a stream's body starts here"),
                    );
                    self.skip_to_next_item();
                    return None;
                }
                let body = self.body();
                let span = Span::new(start, self.prev_end());
                Some(Item::Stream(StreamDef { name, params, body, span }))
            }
            Tok::Colon => {
                self.bump();
                let value = self.line_value();
                let span = Span::new(start, self.prev_end());
                Some(Item::Binding(Binding { name, value, span }))
            }
            _ => {
                let t = self.tok().clone();
                self.diags.push(
                    Diagnostic::error("syntax", format!("expected `(`, `{{` or `:` after `{}`", name.name))
                        .primary(t.span, "a stream needs a body; a binding needs `:`"),
                );
                self.skip_to_next_item();
                None
            }
        }
    }

    /// The value after a top-level `:`, which ends at the end of its line.
    fn line_value(&mut self) -> Expr {
        self.nl_stop = true;
        self.depth = 0;
        let value = self.value();
        self.nl_stop = false;
        if !self.tok().nl_before && self.kind() != Tok::Eof {
            let t = self.tok().clone();
            self.diags.push(
                Diagnostic::error("syntax", format!("expected a line break, found {}", t.kind.describe()))
                    .primary(t.span, "a top-level binding ends at the end of its line"),
            );
            self.skip_to_next_item();
        }
        value
    }

    /// Skips to the next name that starts a line outside brackets.
    fn skip_to_next_item(&mut self) {
        let base = self.depth;
        loop {
            match self.kind() {
                Tok::Eof => return,
                Tok::Name if self.tok().nl_before && self.depth <= base => return,
                _ => {
                    self.bump();
                }
            }
        }
    }

    fn params(&mut self) -> Vec<Param> {
        self.bump();
        let mut params = Vec::new();
        while self.kind() != Tok::RParen && self.kind() != Tok::Eof {
            match self.ident() {
                Some(name) => params.push(Param { name }),
                None => {
                    let t = self.tok().clone();
                    self.diags.push(
                        Diagnostic::error("syntax", format!("expected an input name, found {}", t.kind.describe()))
                            .primary(t.span, "inputs are names, with `_t` for an anchor"),
                    );
                    while !matches!(self.kind(), Tok::Comma | Tok::RParen | Tok::LBrace | Tok::Eof) {
                        self.bump();
                    }
                }
            }
            if !self.eat(Tok::Comma) {
                break;
            }
        }
        self.expect(Tok::RParen, "to close the inputs");
        params
    }

    fn body(&mut self) -> Body {
        let start = self.bump().span.start;
        let mut entries = Vec::new();
        loop {
            if matches!(self.kind(), Tok::RBrace | Tok::Eof) {
                break;
            }
            let before = self.pos;
            if let Some(e) = self.entry() {
                entries.push(e);
            }
            if self.eat(Tok::Comma) {
                continue;
            }
            if matches!(self.kind(), Tok::RBrace | Tok::Eof) {
                break;
            }
            let t = self.tok().clone();
            let at = Span::new(self.prev_end(), self.prev_end());
            self.diags.push(
                Diagnostic::error("syntax", format!("expected `,` or `}}`, found {}", t.kind.describe()))
                    .primary(if t.nl_before { at } else { t.span }, "entries are separated by commas")
                    .help("add a `,` after the entry"),
            );
            if t.nl_before && self.pos > before {
                continue;
            }
            self.recover_in_body();
        }
        self.expect(Tok::RBrace, "to close the body");
        Body { entries, span: Span::new(start, self.prev_end()) }
    }

    /// Skips to the next `,` or the closing `}` of the current body.
    fn recover_in_body(&mut self) {
        let base = self.depth;
        loop {
            match self.kind() {
                Tok::Eof => return,
                Tok::Comma if self.depth == base => {
                    self.bump();
                    return;
                }
                Tok::RBrace if self.depth == base => return,
                _ => {
                    self.bump();
                }
            }
        }
    }

    fn entry(&mut self) -> Option<Entry> {
        let start = self.tok().span.start;
        match self.kind() {
            Tok::LBrack => {
                let scope = self.scope();
                self.expect(Tok::Colon, "between the scope and its value");
                let value = self.value();
                Some(Entry::Scoped { scope, value, span: Span::new(start, self.prev_end()) })
            }
            Tok::Name => {
                let name = self.ident().unwrap();
                match self.kind() {
                    Tok::Colon => {
                        self.bump();
                        let value = self.value();
                        Some(Entry::Keyed { name, value, span: Span::new(start, self.prev_end()) })
                    }
                    Tok::LParen if name.tags.is_empty() => {
                        let args = self.args();
                        Some(Entry::Call { name, args, span: Span::new(start, self.prev_end()) })
                    }
                    _ => {
                        let t = self.tok().clone();
                        self.diags.push(
                            Diagnostic::error("syntax", format!("expected `:` or `(` after `{}`", name.name))
                                .primary(t.span, "an entry is `[scope] : value`, `name: value` or `name(inputs)`"),
                        );
                        self.recover_in_body();
                        None
                    }
                }
            }
            _ => {
                let t = self.tok().clone();
                self.diags.push(
                    Diagnostic::error("syntax", format!("expected an entry, found {}", t.kind.describe()))
                        .primary(t.span, "an entry is `[scope] : value`, `name: value` or `name(inputs)`"),
                );
                self.recover_in_body();
                None
            }
        }
    }

    fn scope(&mut self) -> Scope {
        let start = self.bump().span.start;
        let mut s = Scope { start: None, end: None, arrow: false, span: Span::default() };
        if self.eat(Tok::Arrow) {
            s.arrow = true;
            if self.kind() != Tok::RBrack {
                s.end = Some(self.sum());
            }
        } else {
            s.start = Some(self.sum());
            if self.eat(Tok::Arrow) {
                s.arrow = true;
                if self.kind() != Tok::RBrack {
                    s.end = Some(self.sum());
                }
            }
        }
        if !self.expect(Tok::RBrack, "to close the scope") {
            while !matches!(self.kind(), Tok::RBrack | Tok::Colon | Tok::Comma | Tok::RBrace | Tok::Eof) {
                self.bump();
            }
            self.eat(Tok::RBrack);
        }
        s.span = Span::new(start, self.prev_end());
        s
    }

    // ---- values ----
    //
    // Values are parsed from a work list rather than by recursion, so their nesting is bounded by
    // memory and not by the call stack. Each frame is a rule of isn.ebnf waiting for the value it
    // asked for.

    fn value(&mut self) -> Expr {
        self.expr(Want::Value)
    }

    fn sum(&mut self) -> Expr {
        self.expr(Want::Sum)
    }

    fn expr(&mut self, mut want: Want) -> Expr {
        let mut frames = Vec::new();
        loop {
            let mut done = loop {
                match want {
                    Want::Value => {
                        frames.push(Frame::Value);
                        want = Want::Sum;
                    }
                    Want::Sum => {
                        frames.push(Frame::Sum { first: None, links: Vec::new(), op: BinOp::Add });
                        frames.push(Frame::Product { first: None, links: Vec::new(), next: Join::Mul });
                        want = Want::Unary;
                    }
                    Want::Unary => {
                        while self.at(Tok::Minus) {
                            let start = self.bump().span.start;
                            frames.push(Frame::Neg(start));
                        }
                        frames.push(Frame::Base);
                        frames.push(Frame::Postfix);
                        want = Want::Primary;
                    }
                    Want::Primary => match self.primary() {
                        Ok(e) => break e,
                        Err((start, saved)) => {
                            frames.push(Frame::Paren(start, saved));
                            want = Want::Value;
                        }
                    },
                }
            };
            loop {
                let Some(frame) = frames.pop() else { return done };
                match self.give(frame, done, &mut frames) {
                    Ok(e) => done = e,
                    Err(w) => {
                        want = w;
                        break;
                    }
                }
            }
        }
    }

    /// Hands a finished value to the frame that asked for it. Returns the frame's own value when it
    /// is complete, or what it asks for next, with the frame pushed back.
    fn give(&mut self, frame: Frame, done: Expr, frames: &mut Vec<Frame>) -> Result<Expr, Want> {
        match frame {
            Frame::Value => {
                if self.eat(Tok::Arrow) {
                    frames.push(Frame::Path(done));
                    return Err(Want::Sum);
                }
                Ok(done)
            }
            Frame::Path(a) => {
                let span = a.span.to(done.span);
                Ok(Expr::new(ExprKind::Path(Box::new(a), Box::new(done)), span))
            }
            Frame::Sum { first, mut links, op } => {
                let first = match first {
                    None => done,
                    Some(first) => {
                        push_link(&first, &mut links, op, done);
                        first
                    }
                };
                let op = if self.at(Tok::Plus) {
                    BinOp::Add
                } else if self.at(Tok::Minus) {
                    BinOp::Sub
                } else {
                    return Ok(Expr::chain(first, links));
                };
                self.bump();
                frames.push(Frame::Sum { first: Some(first), links, op });
                frames.push(Frame::Product { first: None, links: Vec::new(), next: Join::Mul });
                Err(Want::Unary)
            }
            Frame::Product { first, mut links, next } => {
                let first = match (first, next) {
                    (None, _) => done,
                    (Some(first), Join::Mul) => {
                        push_link(&first, &mut links, BinOp::Mul, done);
                        first
                    }
                    (Some(first), Join::Div) => {
                        if self.juxtaposed() && matches!(done.kind, ExprKind::Num(_)) && self.kind() == Tok::Name {
                            frames.push(Frame::Product { first: Some(first), links, next: Join::Ambiguous(done) });
                            return Err(Want::Unary);
                        }
                        push_link(&first, &mut links, BinOp::Div, done);
                        first
                    }
                    (Some(first), Join::Ambiguous(rhs)) => {
                        let j = done;
                        let lhs = links.last().map_or(first.span, |l| l.span);
                        let whole = lhs.to(j.span);
                        let (a, n, v) = (self.text(lhs), self.text(rhs.span), self.text(j.span));
                        self.diags.push(
                            Diagnostic::error("ambiguous-division", format!("`{}` can be read two ways", self.text(whole)))
                                .primary(whole, format!("{a}/({n}*{v}), or ({a}/{n})*{v}?"))
                                .help(format!("write `{a}/({n}*{v})` or `({a}/{n})*{v}`")),
                        );
                        let span = rhs.span.to(j.span);
                        let rhs = Expr::chain(rhs, vec![Link { op: BinOp::Mul, rhs: j, span }]);
                        push_link(&first, &mut links, BinOp::Div, rhs);
                        first
                    }
                    (Some(first), Join::Juxtaposed { left, number }) => {
                        let rhs = done;
                        let both = left.to(rhs.span);
                        let label = if number && matches!(rhs.strip().kind, ExprKind::Name(_)) {
                            "a number followed by a name"
                        } else {
                            "two values side by side"
                        };
                        self.diags.push(
                            Diagnostic::error("juxtaposition", format!("`{}` is not a product in the language", self.text(both)))
                                .primary(both, label)
                                .note("juxtaposition belongs to the notation, not the language")
                                .help(format!("write `{}*{}`", self.text(left), self.text(rhs.span))),
                        );
                        push_link(&first, &mut links, BinOp::Mul, rhs);
                        first
                    }
                };
                let next = if self.at(Tok::Star) {
                    self.bump();
                    Join::Mul
                } else if self.at(Tok::Slash) {
                    self.bump();
                    Join::Div
                } else if self.juxtaposed() && !self.layout_stop() {
                    let last = last_operand(links.last().map_or(&first, |l| &l.rhs));
                    Join::Juxtaposed { left: last.span, number: matches!(last.kind, ExprKind::Num(_)) }
                } else {
                    return Ok(Expr::chain(first, links));
                };
                frames.push(Frame::Product { first: Some(first), links, next });
                Err(Want::Unary)
            }
            Frame::Neg(start) => {
                let span = Span::new(start, done.span.end);
                Ok(Expr::new(ExprKind::Neg(Box::new(done)), span))
            }
            Frame::Base => {
                if self.at(Tok::Caret) {
                    self.bump();
                    frames.push(Frame::Exponent(done));
                    return Err(Want::Unary);
                }
                Ok(done)
            }
            Frame::Exponent(base) => {
                let span = base.span.to(done.span);
                Ok(Expr::new(ExprKind::Bin(BinOp::Pow, Box::new(base), Box::new(done)), span))
            }
            Frame::Postfix => {
                let mut e = done;
                loop {
                    if self.at(Tok::LParen) && !self.tok().nl_before {
                        self.bump();
                        if self.kind() != Tok::RParen && self.kind() != Tok::Eof {
                            frames.push(Frame::Postfix);
                            frames.push(Frame::Args(e, Vec::new()));
                            return Err(Want::Value);
                        }
                        e = self.close_call(e, Vec::new());
                    } else if self.at(Tok::Tag) {
                        let tag = self.bump().span;
                        let span = e.span.to(tag);
                        e = Expr::new(ExprKind::Tag(Box::new(e), tag), span);
                    } else {
                        return Ok(e);
                    }
                }
            }
            Frame::Args(callee, mut args) => {
                args.push(done);
                if self.eat(Tok::Comma) && self.kind() != Tok::RParen && self.kind() != Tok::Eof {
                    frames.push(Frame::Args(callee, args));
                    return Err(Want::Value);
                }
                Ok(self.close_call(callee, args))
            }
            Frame::Paren(start, saved) => {
                self.nl_stop = saved;
                self.expect(Tok::RParen, "to close the parenthesis");
                let span = Span::new(start, self.prev_end());
                Ok(Expr::new(ExprKind::Paren(Box::new(done)), span))
            }
        }
    }

    /// An operand that follows another with no operator between them, on the same line.
    fn juxtaposed(&self) -> bool {
        matches!(self.kind(), Tok::Num | Tok::Name | Tok::Inf | Tok::Undefined | Tok::LParen)
            && !self.tok().nl_before
    }

    /// The inputs of a call entry, from its `(`.
    fn args(&mut self) -> Vec<Expr> {
        self.bump();
        let mut args = Vec::new();
        while self.kind() != Tok::RParen && self.kind() != Tok::Eof {
            args.push(self.value());
            if !self.eat(Tok::Comma) {
                break;
            }
        }
        self.close_args();
        args
    }

    /// Ends the inputs of a call, after the last one.
    fn close_args(&mut self) {
        if !self.expect(Tok::RParen, "to close the call") {
            while !matches!(self.kind(), Tok::RParen | Tok::Comma | Tok::RBrace | Tok::RBrack | Tok::Eof) {
                self.bump();
            }
            self.eat(Tok::RParen);
        }
    }

    fn close_call(&mut self, callee: Expr, args: Vec<Expr>) -> Expr {
        self.close_args();
        let span = Span::new(callee.span.start, self.prev_end());
        Expr::new(ExprKind::Call(Box::new(callee), args), span)
    }

    /// A primary value, or the offset of a parenthesis just opened and the layout rule outside it.
    fn primary(&mut self) -> Result<Expr, (usize, bool)> {
        let t = self.tok().clone();
        if self.layout_stop() {
            return Ok(self.missing_value(&t));
        }
        Ok(match t.kind {
            Tok::Num => {
                self.bump();
                let n = Num::parse_literal(&t.text).expect("the lexer only produces valid numbers");
                Expr::new(ExprKind::Num(n), t.span)
            }
            Tok::Name => {
                self.bump();
                Expr::new(ExprKind::Name(t.text), t.span)
            }
            Tok::Inf => {
                self.bump();
                Expr::new(ExprKind::Inf, t.span)
            }
            Tok::Undefined => {
                self.bump();
                Expr::new(ExprKind::Undefined, t.span)
            }
            Tok::Tag => {
                self.bump();
                self.diags.push(
                    Diagnostic::error("syntax", "`_t` must follow a value")
                        .primary(t.span, "nothing on its left to place on the axis"),
                );
                Expr::new(ExprKind::Error, t.span)
            }
            Tok::LParen => {
                self.bump();
                return Err((t.span.start, self.nl_stop));
            }
            Tok::LBrace => {
                // A block nests through its entries; only native builds can grow the stack for it.
                let body = crate::deep(|| self.body());
                let span = body.span;
                Expr::new(ExprKind::Block(body), span)
            }
            _ => self.missing_value(&t),
        })
    }

    fn missing_value(&mut self, t: &Token) -> Expr {
        let at = if t.nl_before || t.kind == Tok::Eof { Span::new(self.prev_end(), self.prev_end()) } else { t.span };
        self.diags.push(
            Diagnostic::error("syntax", format!("expected a value, found {}", t.kind.describe()))
                .primary(at, "a value goes here"),
        );
        Expr::new(ExprKind::Error, at)
    }
}

/// What the value parser reads next.
#[derive(Clone, Copy)]
enum Want {
    Value,
    Sum,
    Unary,
    Primary,
}

/// A rule waiting for a value.
enum Frame {
    /// `value`: a sum, then perhaps `=>` and the end of a path.
    Value,
    Path(Expr),
    /// `sum`: the terms so far, and the operator before the next.
    Sum { first: Option<Expr>, links: Vec<Link>, op: BinOp },
    /// `product`: the factors so far, and how the next joins them.
    Product { first: Option<Expr>, links: Vec<Link>, next: Join },
    /// `-` at this offset.
    Neg(usize),
    /// `power`: the base, then perhaps `^` and the exponent.
    Base,
    Exponent(Expr),
    /// Calls and tags after a primary value.
    Postfix,
    /// A call's callee and the inputs so far.
    Args(Expr, Vec<Expr>),
    /// A parenthesis opened at this offset, and the layout rule outside it.
    Paren(usize, bool),
}

/// How the next factor of a product joins the factors before it.
enum Join {
    Mul,
    Div,
    /// `a/2v`: the number after `/`, waiting for the name that follows it.
    Ambiguous(Expr),
    /// Two values side by side: the operand on the left, and whether it is a number.
    Juxtaposed { left: Span, number: bool },
}

/// Adds `rhs` to a chain. Its span runs from the start of the chain, as `lhs op rhs` would.
fn push_link(first: &Expr, links: &mut Vec<Link>, op: BinOp, rhs: Expr) {
    let span = links.last().map_or(first.span, |l| l.span).to(rhs.span);
    links.push(Link { op, rhs, span });
}

/// The rightmost operand of a product, used to point at `2v` inside `x + 2v`.
fn last_operand(mut e: &Expr) -> &Expr {
    while let ExprKind::Chain(_, links) = &e.kind
        && let Some(last) = links.last().filter(|l| matches!(l.op, BinOp::Mul | BinOp::Div))
    {
        e = &last.rhs;
    }
    e
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ok(src: &str) -> File {
        let p = parse(src);
        assert!(p.diags.is_empty(), "{:#?}", p.diags);
        p.file
    }

    fn errors(src: &str) -> Vec<String> {
        parse(src).diags.into_iter().map(|d| d.message).collect()
    }

    #[test]
    fn the_ball_parses() {
        let f = ok("ball(xₜ) {\n    [xₜ ⇒ xₜ + 2ₜ] : {\n        velocity: falling,\n    },\n    [xₜ + 2ₜ ⇒] : {\n        velocity: speed,\n        mass: empty,\n    },\n    [xₜ + 2ₜ] : {\n        velocity: stopped,\n    },\n}\n");
        let Item::Stream(s) = &f.items[0] else { panic!() };
        assert_eq!(s.params.len(), 1);
        assert!(s.params[0].is_anchor());
        assert_eq!(s.body.entries.len(), 3);
    }

    #[test]
    fn bindings_end_at_line_breaks() {
        let f = ok("g: 9.8\nlbf: 4.448222*N\nfalling: -9.8*t\n");
        assert_eq!(f.items.len(), 3);
    }

    #[test]
    fn whitespace_before_input_tags_does_not_change_anchors() {
        let f = ok("s(x _t, y ₜ, z // comment\n _t) { [=>] : 1, }\n");
        let Item::Stream(s) = &f.items[0] else { panic!() };
        assert_eq!(s.params.len(), 3);
        assert!(s.params.iter().all(Param::is_anchor));
    }

    #[test]
    fn a_paren_on_a_new_line_is_not_a_call() {
        let p = parse("a: f\n(b): 1\n");
        assert_eq!(p.file.items.len(), 1);
        assert_eq!(p.diags.len(), 1);
        assert_eq!(p.diags[0].message, "expected a definition, found `(`");
    }

    #[test]
    fn precedence() {
        let (e, d) = parse_value("-x^2");
        assert!(d.is_empty());
        assert!(matches!(e.kind, ExprKind::Neg(_)));
        let (e, _) = parse_value("2^3^2");
        let ExprKind::Bin(BinOp::Pow, _, r) = &e.kind else { panic!() };
        assert!(matches!(r.kind, ExprKind::Bin(BinOp::Pow, _, _)));
    }

    #[test]
    fn juxtaposition_is_an_error() {
        assert_eq!(errors("b(x_t, v) {\n    [x_t => x_t + (2v/g)_t] : 1,\n}\n"), ["`2v` is not a product in the language"]);
        assert_eq!(errors("r() {\n    [=>] : a/2v,\n}\n"), ["`a/2v` can be read two ways"]);
    }

    #[test]
    fn a_missing_comma_is_reported_once() {
        assert_eq!(errors("s() {\n    [=>] : 1\n    [0_t] : 2,\n}\n").len(), 1);
    }
}
