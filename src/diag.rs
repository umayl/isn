//! Diagnostics: one structure, rendered as compiler output or as JSON.

use crate::ast::Span;
use serde::Serialize;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Severity {
    Error,
    Warning,
    Hint,
    Info,
}

impl Severity {
    pub fn word(self) -> &'static str {
        match self {
            Severity::Error => "error",
            Severity::Warning => "warning",
            Severity::Hint => "hint",
            Severity::Info => "info",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Label {
    pub span: Span,
    pub text: String,
    pub primary: bool,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Fix {
    pub span: Span,
    pub replacement: String,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Diagnostic {
    pub severity: Severity,
    /// A stable identifier, such as `juxtaposition` or `never-wins`.
    pub code: &'static str,
    pub message: String,
    pub labels: Vec<Label>,
    /// Lines shown for context, without a label.
    pub context: Vec<Span>,
    /// `note: …` and `help: …` lines, in order.
    pub notes: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub fixes: Vec<Fix>,
}

impl Diagnostic {
    pub fn new(severity: Severity, code: &'static str, message: impl Into<String>) -> Self {
        Diagnostic {
            severity,
            code,
            message: message.into(),
            labels: Vec::new(),
            context: Vec::new(),
            notes: Vec::new(),
            fixes: Vec::new(),
        }
    }

    pub fn error(code: &'static str, message: impl Into<String>) -> Self {
        Self::new(Severity::Error, code, message)
    }

    pub fn warning(code: &'static str, message: impl Into<String>) -> Self {
        Self::new(Severity::Warning, code, message)
    }

    pub fn hint(code: &'static str, message: impl Into<String>) -> Self {
        Self::new(Severity::Hint, code, message)
    }

    pub fn info(code: &'static str, message: impl Into<String>) -> Self {
        Self::new(Severity::Info, code, message)
    }

    /// The primary label, drawn with `^`. The first one sets the `-->` location.
    pub fn primary(mut self, span: Span, text: impl Into<String>) -> Self {
        self.labels.push(Label { span, text: text.into(), primary: true });
        self
    }

    /// A secondary label, drawn with `-`.
    pub fn secondary(mut self, span: Span, text: impl Into<String>) -> Self {
        self.labels.push(Label { span, text: text.into(), primary: false });
        self
    }

    pub fn context(mut self, span: Span) -> Self {
        self.context.push(span);
        self
    }

    pub fn note(mut self, text: impl AsRef<str>) -> Self {
        self.notes.push(format!("note: {}", text.as_ref()));
        self
    }

    pub fn help(mut self, text: impl AsRef<str>) -> Self {
        self.notes.push(format!("help: {}", text.as_ref()));
        self
    }

    pub fn fix(mut self, span: Span, replacement: &str) -> Self {
        self.fixes.push(Fix { span, replacement: replacement.into() });
        self
    }

    pub fn location(&self) -> Option<Span> {
        self.labels.first().map(|l| l.span)
    }
}

/// Source text with a line index, for turning byte offsets into lines and columns.
pub struct Source<'a> {
    pub name: &'a str,
    pub text: &'a str,
    line_starts: Vec<usize>,
}

pub(crate) fn line_starts(text: &str) -> Vec<usize> {
    let bytes = text.as_bytes();
    let mut starts = vec![0];
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'\r' {
            i += 1;
            if bytes.get(i) == Some(&b'\n') {
                i += 1;
            }
            starts.push(i);
        } else if bytes[i] == b'\n' {
            i += 1;
            starts.push(i);
        } else {
            i += 1;
        }
    }
    starts
}

impl<'a> Source<'a> {
    pub fn new(name: &'a str, text: &'a str) -> Self {
        let line_starts = line_starts(text);
        Source { name, text, line_starts }
    }

    /// 1-based line of a byte offset.
    pub fn line(&self, offset: usize) -> usize {
        match self.line_starts.binary_search(&offset) {
            Ok(i) => i + 1,
            Err(i) => i,
        }
    }

    /// 0-based column of a byte offset, counted in characters.
    pub fn col(&self, offset: usize) -> usize {
        let start = self.line_starts[self.line(offset) - 1];
        self.text[start..offset.min(self.text.len())].chars().count()
    }

    pub fn line_text(&self, line: usize) -> &'a str {
        let start = self.line_starts[line - 1];
        let end = self.line_starts.get(line).map_or(self.text.len(), |&e| e - 1);
        self.text[start..end].trim_end_matches('\r')
    }

    pub fn slice(&self, span: Span) -> &'a str {
        &self.text[span.start..span.end]
    }
}

/// Renders a diagnostic in the format of README section VII.G.
pub fn render(d: &Diagnostic, src: &Source) -> String {
    let mut shown: Vec<usize> = d
        .labels
        .iter()
        .map(|l| src.line(l.span.start))
        .chain(d.context.iter().map(|s| src.line(s.start)))
        .collect();
    shown.sort_unstable();
    shown.dedup();
    let mut out = format!("{}: {}", d.severity.word(), d.message);
    let Some(first) = d.labels.first() else {
        for n in &d.notes {
            out.push_str(&format!("\n = {n}"));
        }
        return out;
    };
    let width = shown.last().map_or(1, |l| l.to_string().len());
    let gutter = format!("{}|", " ".repeat(width + 1));
    let (pl, pc) = (src.line(first.span.start), src.col(first.span.start));
    out.push_str(&format!("\n{}--> {}:{}:{}", " ".repeat(width), src.name, pl, pc + 1));
    out.push_str(&format!("\n{gutter}"));
    let mut prev: Option<usize> = None;
    for &ln in &shown {
        if prev.is_some_and(|p| ln != p + 1) {
            out.push_str("\n...");
        }
        let text = src.line_text(ln);
        out.push_str(&format!("\n{ln:>width$} |"));
        if !text.is_empty() {
            out.push(' ');
            out.push_str(text);
        }
        for l in d.labels.iter().filter(|l| src.line(l.span.start) == ln) {
            let col = src.col(l.span.start);
            let line_end = src.line_starts.get(ln).map_or(src.text.len(), |&e| e - 1);
            let end = l.span.end.min(line_end).max(l.span.start);
            let len = src.text[l.span.start..end].chars().count().max(1);
            let ch = if l.primary { "^" } else { "-" };
            out.push_str(&format!("\n{gutter} {}{}", " ".repeat(col), ch.repeat(len)));
            if !l.text.is_empty() {
                out.push(' ');
                out.push_str(&l.text);
            }
        }
        prev = Some(ln);
    }
    if !d.notes.is_empty() {
        out.push_str(&format!("\n{gutter}"));
        for n in &d.notes {
            out.push_str(&format!("\n{}= {n}", " ".repeat(width + 1)));
        }
    }
    out
}

/// Renders a list of diagnostics, separated by blank lines.
pub fn render_all(ds: &[Diagnostic], src: &Source) -> String {
    ds.iter().map(|d| render(d, src)).collect::<Vec<_>>().join("\n\n")
}

#[derive(Serialize)]
struct JsonLabel<'a> {
    line: usize,
    col: usize,
    end_line: usize,
    end_col: usize,
    text: &'a str,
    primary: bool,
}

#[derive(Serialize)]
struct JsonDiagnostic<'a> {
    severity: Severity,
    code: &'a str,
    message: &'a str,
    file: &'a str,
    labels: Vec<JsonLabel<'a>>,
    notes: &'a [String],
}

/// Diagnostics as JSON, with 1-based lines and columns counted in characters.
pub fn to_json(ds: &[Diagnostic], src: &Source) -> serde_json::Value {
    let list: Vec<JsonDiagnostic> = ds
        .iter()
        .map(|d| JsonDiagnostic {
            severity: d.severity,
            code: d.code,
            message: &d.message,
            file: src.name,
            labels: d
                .labels
                .iter()
                .map(|l| JsonLabel {
                    line: src.line(l.span.start),
                    col: src.col(l.span.start) + 1,
                    end_line: src.line(l.span.end),
                    end_col: src.col(l.span.end) + 1,
                    text: &l.text,
                    primary: l.primary,
                })
                .collect(),
            notes: &d.notes,
        })
        .collect();
    serde_json::to_value(list).expect("diagnostics serialize")
}
