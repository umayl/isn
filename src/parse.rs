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
        while self.kind() == Tok::Tag && !self.tok().space_before {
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

    fn value(&mut self) -> Expr {
        let a = self.sum();
        if self.eat(Tok::Arrow) {
            let b = self.sum();
            let span = a.span.to(b.span);
            return Expr::new(ExprKind::Path(Box::new(a), Box::new(b)), span);
        }
        a
    }

    fn sum(&mut self) -> Expr {
        let mut lhs = self.product();
        loop {
            let op = if self.at(Tok::Plus) {
                BinOp::Add
            } else if self.at(Tok::Minus) {
                BinOp::Sub
            } else {
                break;
            };
            self.bump();
            let rhs = self.product();
            let span = lhs.span.to(rhs.span);
            lhs = Expr::new(ExprKind::Bin(op, Box::new(lhs), Box::new(rhs)), span);
        }
        lhs
    }

    /// An operand that follows another with no operator between them, on the same line.
    fn juxtaposed(&self) -> bool {
        matches!(self.kind(), Tok::Num | Tok::Name | Tok::Inf | Tok::Undefined | Tok::LParen)
            && !self.tok().nl_before
    }

    fn product(&mut self) -> Expr {
        let mut lhs = self.unary();
        loop {
            if self.at(Tok::Star) {
                self.bump();
                let rhs = self.unary();
                let span = lhs.span.to(rhs.span);
                lhs = Expr::new(ExprKind::Bin(BinOp::Mul, Box::new(lhs), Box::new(rhs)), span);
            } else if self.at(Tok::Slash) {
                self.bump();
                let mut rhs = self.unary();
                if self.juxtaposed() && matches!(rhs.kind, ExprKind::Num(_)) && self.kind() == Tok::Name {
                    let j = self.unary();
                    let whole = lhs.span.to(j.span);
                    let (a, n, v) = (self.text(lhs.span), self.text(rhs.span), self.text(j.span));
                    self.diags.push(
                        Diagnostic::error("ambiguous-division", format!("`{}` can be read two ways", self.text(whole)))
                            .primary(whole, format!("{a}/({n}*{v}), or ({a}/{n})*{v}?"))
                            .help(format!("write `{a}/({n}*{v})` or `({a}/{n})*{v}`")),
                    );
                    let span = rhs.span.to(j.span);
                    rhs = Expr::new(ExprKind::Bin(BinOp::Mul, Box::new(rhs), Box::new(j)), span);
                }
                let span = lhs.span.to(rhs.span);
                lhs = Expr::new(ExprKind::Bin(BinOp::Div, Box::new(lhs), Box::new(rhs)), span);
            } else if self.juxtaposed() && !self.layout_stop() {
                let left = last_operand(&lhs).span;
                let rhs = self.unary();
                let both = left.to(rhs.span);
                let label = if matches!(last_operand(&lhs).kind, ExprKind::Num(_)) && matches!(rhs.strip().kind, ExprKind::Name(_)) {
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
                let span = lhs.span.to(rhs.span);
                lhs = Expr::new(ExprKind::Bin(BinOp::Mul, Box::new(lhs), Box::new(rhs)), span);
            } else {
                break;
            }
        }
        lhs
    }

    fn unary(&mut self) -> Expr {
        if self.at(Tok::Minus) {
            let start = self.bump().span.start;
            let e = self.unary();
            let span = Span::new(start, e.span.end);
            return Expr::new(ExprKind::Neg(Box::new(e)), span);
        }
        self.power()
    }

    fn power(&mut self) -> Expr {
        let base = self.postfix();
        if self.at(Tok::Caret) {
            self.bump();
            let exp = self.unary();
            let span = base.span.to(exp.span);
            return Expr::new(ExprKind::Bin(BinOp::Pow, Box::new(base), Box::new(exp)), span);
        }
        base
    }

    fn postfix(&mut self) -> Expr {
        let mut e = self.primary();
        loop {
            if self.at(Tok::LParen) && !self.tok().nl_before {
                let args = self.args();
                let span = Span::new(e.span.start, self.prev_end());
                e = Expr::new(ExprKind::Call(Box::new(e), args), span);
            } else if self.at(Tok::Tag) {
                let tag = self.bump().span;
                let span = e.span.to(tag);
                e = Expr::new(ExprKind::Tag(Box::new(e), tag), span);
            } else {
                break;
            }
        }
        e
    }

    fn args(&mut self) -> Vec<Expr> {
        self.bump();
        let mut args = Vec::new();
        while self.kind() != Tok::RParen && self.kind() != Tok::Eof {
            args.push(self.value());
            if !self.eat(Tok::Comma) {
                break;
            }
        }
        if !self.expect(Tok::RParen, "to close the call") {
            while !matches!(self.kind(), Tok::RParen | Tok::Comma | Tok::RBrace | Tok::RBrack | Tok::Eof) {
                self.bump();
            }
            self.eat(Tok::RParen);
        }
        args
    }

    fn primary(&mut self) -> Expr {
        let t = self.tok().clone();
        if self.layout_stop() {
            return self.missing_value(&t);
        }
        match t.kind {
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
                let saved = self.nl_stop;
                let inner = self.value();
                self.nl_stop = saved;
                self.expect(Tok::RParen, "to close the parenthesis");
                let span = Span::new(t.span.start, self.prev_end());
                Expr::new(ExprKind::Paren(Box::new(inner)), span)
            }
            Tok::LBrace => {
                let body = self.body();
                let span = body.span;
                Expr::new(ExprKind::Block(body), span)
            }
            _ => self.missing_value(&t),
        }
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

/// The rightmost operand of a product, used to point at `2v` inside `x + 2v`.
fn last_operand(e: &Expr) -> &Expr {
    match &e.kind {
        ExprKind::Bin(BinOp::Mul | BinOp::Div, _, r) => last_operand(r),
        _ => e,
    }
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
        let ExprKind::Bin(BinOp::Pow, _, r) = e.kind else { panic!() };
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
