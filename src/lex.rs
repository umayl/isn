//! The lexer: Unicode aliases become ASCII tokens, and every token keeps its source range.

use crate::ast::Span;
use crate::diag::Diagnostic;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tok {
    Num,
    Name,
    Tag,
    Arrow,
    Inf,
    Undefined,
    LParen,
    RParen,
    LBrack,
    RBrack,
    LBrace,
    RBrace,
    Colon,
    Comma,
    Plus,
    Minus,
    Star,
    Slash,
    Caret,
    Eof,
}

impl Tok {
    pub fn describe(self) -> &'static str {
        match self {
            Tok::Num => "a number",
            Tok::Name => "a name",
            Tok::Tag => "`_t`",
            Tok::Arrow => "`=>`",
            Tok::Inf => "`inf`",
            Tok::Undefined => "`undefined`",
            Tok::LParen => "`(`",
            Tok::RParen => "`)`",
            Tok::LBrack => "`[`",
            Tok::RBrack => "`]`",
            Tok::LBrace => "`{`",
            Tok::RBrace => "`}`",
            Tok::Colon => "`:`",
            Tok::Comma => "`,`",
            Tok::Plus => "`+`",
            Tok::Minus => "`-`",
            Tok::Star => "`*`",
            Tok::Slash => "`/`",
            Tok::Caret => "`^`",
            Tok::Eof => "the end of the file",
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Token {
    pub kind: Tok,
    pub span: Span,
    /// The text of a number or name; empty otherwise.
    pub text: String,
    /// A line break comes between this token and the one before it.
    pub nl_before: bool,
    /// Whitespace or a comment comes between this token and the one before it.
    pub space_before: bool,
}

/// Letters allowed in names beyond ASCII, as in the `LETTER` production of isn.ebnf.
pub fn is_letter(c: char) -> bool {
    matches!(c as u32, 0xC0..=0xD6 | 0xD8..=0xF6 | 0xF8..=0x24F | 0x391..=0x3A9 | 0x3B1..=0x3C9 | 0x410..=0x44F)
}

pub fn is_name_start(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_' || is_letter(c)
}

fn is_name_char(c: char) -> bool {
    is_name_start(c) || c.is_ascii_digit()
}

fn superscript(c: char) -> Option<char> {
    Some(match c {
        '⁰' => '0',
        '¹' => '1',
        '²' => '2',
        '³' => '3',
        '⁴' => '4',
        '⁵' => '5',
        '⁶' => '6',
        '⁷' => '7',
        '⁸' => '8',
        '⁹' => '9',
        '⁻' => '-',
        _ => return None,
    })
}

struct Lexer<'a> {
    src: &'a str,
    pos: usize,
    toks: Vec<Token>,
    diags: Vec<Diagnostic>,
    nl: bool,
    space: bool,
}

impl<'a> Lexer<'a> {
    fn peek(&self) -> Option<char> {
        self.src[self.pos..].chars().next()
    }

    fn peek2(&self) -> Option<char> {
        let mut it = self.src[self.pos..].chars();
        it.next();
        it.next()
    }

    fn push(&mut self, kind: Tok, start: usize, end: usize, text: &str) {
        self.toks.push(Token {
            kind,
            span: Span::new(start, end),
            text: text.to_string(),
            nl_before: self.nl,
            space_before: self.space,
        });
        self.nl = false;
        self.space = false;
    }

    fn run(mut self) -> (Vec<Token>, Vec<Diagnostic>) {
        let mut quoted = false;
        let mut escaped = false;
        while let Some(c) = self.peek() {
            let start = self.pos;
            let in_quoted = quoted;
            if c == '"' && !escaped {
                quoted = !quoted;
            }
            escaped = quoted && c == '\\' && !escaped;
            match c {
                '\n' => {
                    self.nl = true;
                    self.space = true;
                    self.pos += 1;
                }
                ' ' | '\t' | '\r' => {
                    self.space = true;
                    self.pos += 1;
                }
                '/' if self.peek2() == Some('/') => {
                    let end = self.src[self.pos..].find('\n').map_or(self.src.len(), |i| self.pos + i);
                    self.pos = end;
                    self.space = true;
                }
                '0'..='9' => self.number(),
                c if is_name_start(c) => self.name(),
                c if superscript(c).is_some() => self.superscripts(),
                '=' if self.peek2() == Some('>') => {
                    self.pos += 2;
                    self.push(Tok::Arrow, start, self.pos, "");
                }
                _ => {
                    self.pos += c.len_utf8();
                    let kind = match c {
                        '⇒' => Tok::Arrow,
                        'ₜ' => Tok::Tag,
                        '∞' => Tok::Inf,
                        '(' => Tok::LParen,
                        ')' => Tok::RParen,
                        '[' => Tok::LBrack,
                        ']' => Tok::RBrack,
                        '{' => Tok::LBrace,
                        '}' => Tok::RBrace,
                        ':' => Tok::Colon,
                        ',' => Tok::Comma,
                        '+' => Tok::Plus,
                        '-' | '−' => Tok::Minus,
                        '*' | '·' => Tok::Star,
                        '/' => Tok::Slash,
                        '^' => Tok::Caret,
                        _ => {
                            self.unknown(c, start, in_quoted);
                            continue;
                        }
                    };
                    self.push(kind, start, self.pos, "");
                }
            }
        }
        let end = self.src.len();
        self.push(Tok::Eof, end, end, "");
        (self.toks, self.diags)
    }

    fn unknown(&mut self, c: char, start: usize, in_quoted: bool) {
        let span = Span::new(start, self.pos);
        let mut d = Diagnostic::error("unknown-character", format!("`{c}` is not part of the language"))
            .primary(span, "unexpected character");
        d = match c {
            '½' | '¼' | '¾' | '⅓' | '⅔' => d.help("fractions belong to the notation: write a division such as `1/2`"),
            '×' | '⋅' => {
                let d = d.help("write `*`");
                if in_quoted { d } else { d.fix(span, "*") }
            }
            '÷' => {
                let d = d.help("write `/`");
                if in_quoted { d } else { d.fix(span, "/") }
            }
            '<' | '>' | '=' | '≤' | '≥' | '≠' => d
                .note("ISN has no comparison operators: a comparison is a scope read at a value")
                .help("see README section V.A"),
            _ => d,
        };
        self.diags.push(d);
    }

    fn digits(&mut self) {
        while self.peek().is_some_and(|c| c.is_ascii_digit()) {
            self.pos += 1;
        }
    }

    fn number(&mut self) {
        let start = self.pos;
        self.digits();
        if self.peek() == Some('.') && self.peek2().is_some_and(|c| c.is_ascii_digit()) {
            self.pos += 1;
            self.digits();
        }
        if matches!(self.peek(), Some('e' | 'E')) {
            let rest = &self.src[self.pos + 1..];
            let skip = if rest.starts_with(['+', '-']) { 1 } else { 0 };
            if rest[skip..].starts_with(|c: char| c.is_ascii_digit()) {
                self.pos += 1 + skip;
                self.digits();
            }
        }
        let text = &self.src[start..self.pos];
        self.push(Tok::Num, start, self.pos, text);
    }

    fn name(&mut self) {
        let start = self.pos;
        while self.peek().is_some_and(is_name_char) {
            self.pos += self.peek().unwrap().len_utf8();
        }
        let end = self.pos;
        let mut base_end = end;
        while self.src[start..base_end].ends_with("_t") {
            base_end -= 2;
        }
        if base_end > start {
            let text = &self.src[start..base_end];
            let kind = match text {
                "inf" => Tok::Inf,
                "undefined" => Tok::Undefined,
                _ => Tok::Name,
            };
            self.push(kind, start, base_end, if kind == Tok::Name { text } else { "" });
        }
        let mut at = base_end;
        while at < end {
            self.push(Tok::Tag, at, at + 2, "");
            at += 2;
        }
    }

    /// `x²` lexes as `x ^ 2`, and `x⁻¹` as `x ^ - 1`.
    fn superscripts(&mut self) {
        let start = self.pos;
        let mut first = true;
        let mut digits = String::new();
        let mut digits_start = None;
        while let Some(c) = self.peek() {
            let Some(d) = superscript(c) else { break };
            let at = self.pos;
            self.pos += c.len_utf8();
            if first {
                self.push(Tok::Caret, start, start, "");
                first = false;
            }
            if d == '-' {
                if !digits.is_empty() {
                    self.pos = at;
                    break;
                }
                self.push(Tok::Minus, at, self.pos, "");
            } else {
                digits_start.get_or_insert(at);
                digits.push(d);
            }
        }
        if let Some(ds) = digits_start {
            let end = self.pos;
            self.push(Tok::Num, ds, end, &digits.clone());
        }
    }
}

/// Splits source text into tokens. The last token is always `Eof`.
pub fn lex(src: &str) -> (Vec<Token>, Vec<Diagnostic>) {
    Lexer { src, pos: 0, toks: Vec::new(), diags: Vec::new(), nl: false, space: false }.run()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn kinds(s: &str) -> Vec<Tok> {
        lex(s).0.into_iter().map(|t| t.kind).collect()
    }

    #[test]
    fn unicode_aliases_become_ascii_tokens() {
        assert_eq!(kinds("[xₜ ⇒ ∞ₜ]"), kinds("[x_t => inf_t]"));
        assert_eq!(kinds("a·b − c"), kinds("a*b - c"));
        assert_eq!(kinds("t²"), kinds("t^2"));
        assert_eq!(kinds("x⁻¹"), kinds("x^-1"));
    }

    #[test]
    fn trailing_tags_split_repeatedly() {
        let (t, _) = lex("x_t_t");
        assert_eq!(t.iter().map(|t| t.kind).collect::<Vec<_>>(), [Tok::Name, Tok::Tag, Tok::Tag, Tok::Eof]);
        assert_eq!(t[0].text, "x");
        assert_eq!(kinds("(a)_t"), [Tok::LParen, Tok::Name, Tok::RParen, Tok::Tag, Tok::Eof]);
        assert_eq!(kinds("undefined_t"), [Tok::Undefined, Tok::Tag, Tok::Eof]);
        assert_eq!(kinds("x_tt"), [Tok::Name, Tok::Eof]);
    }

    #[test]
    fn letters_follow_the_grammar() {
        assert_eq!(kinds("ΔA"), [Tok::Name, Tok::Eof]);
        assert!(!is_letter('×') && !is_letter('÷') && !is_letter('·') && !is_letter('ₜ'));
        let (_, d) = lex("½");
        assert_eq!(d.len(), 1);
    }

    #[test]
    fn layout_flags() {
        let (t, _) = lex("a\n(b) // c\n d");
        assert!(!t[0].nl_before && t[1].nl_before && t[4].nl_before && t[4].space_before);
    }
}
