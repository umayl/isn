use isn::api::{
    Diagnostic as ApiDiagnostic, Model, Origin, Reading, Request, Severity, Span, Value, respond,
};
use isn::desugar::compile;
use isn::diag::{Source, render_all};
use isn::lex::{Tok, lex};
use isn::parse::parse_value;
use std::collections::HashSet;
use std::io::Read;
use std::process::ExitCode;

mod lsp;

const USAGE: &str = "usage: isn check FILE\n       isn read FILE EXPR --at T [--budget N] [--bind NAME=VALUE]\n       isn json < REQUEST\n       isn lsp\n       isn --help | --version";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args
        .iter()
        .map(String::as_str)
        .collect::<Vec<_>>()
        .as_slice()
    {
        ["check", path] => check(path),
        ["read", path, query, options @ ..] => read(path, query, options),
        ["json"] => json(),
        ["lsp"] => lsp::run(),
        ["help" | "--help" | "-h"] => {
            println!("{USAGE}");
            ExitCode::SUCCESS
        }
        ["--version" | "-V"] => {
            println!("isn {}", env!("CARGO_PKG_VERSION"));
            ExitCode::SUCCESS
        }
        [] | ["check"] => usage(),
        [cmd, ..] if !matches!(*cmd, "check" | "read" | "json" | "lsp") => {
            eprintln!("unknown command `{cmd}`\n{USAGE}");
            ExitCode::from(2)
        }
        _ => usage(),
    }
}

fn usage() -> ExitCode {
    eprintln!("{USAGE}");
    ExitCode::from(2)
}

/// A byte-order mark is an encoding artifact, not content.
fn strip_bom(text: String) -> String {
    match text.strip_prefix('\u{feff}') {
        Some(rest) => rest.to_owned(),
        None => text,
    }
}

fn check(path: &str) -> ExitCode {
    let text = match std::fs::read_to_string(path) {
        Ok(t) => strip_bom(t),
        Err(e) => {
            eprintln!("cannot read {path}: {e}");
            return ExitCode::from(2);
        }
    };
    let (_, diags) = compile(&text);
    if !diags.is_empty() {
        println!("{}", render_all(&diags, &Source::new(path, &text)));
    }
    if diags
        .iter()
        .any(|diagnostic| diagnostic.severity == isn::diag::Severity::Error)
    {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

struct Binding {
    argument: String,
    name: String,
    value: String,
}

fn read(path: &str, query: &str, options: &[&str]) -> ExitCode {
    let (at, budget, binding_args) = match read_options(options) {
        Ok(options) => options,
        Err(message) => {
            eprintln!("{message}\n{USAGE}");
            return ExitCode::from(2);
        }
    };
    let source = match std::fs::read_to_string(path) {
        Ok(text) => strip_bom(text),
        Err(e) => {
            eprintln!("cannot read {path}: {e}");
            return ExitCode::from(2);
        }
    };
    let (_, diagnostics) = compile(&source);
    if diagnostics
        .iter()
        .any(|diagnostic| diagnostic.severity == isn::diag::Severity::Error)
    {
        println!("{}", render_all(&diagnostics, &Source::new(path, &source)));
        return ExitCode::from(1);
    }
    let base_model = Model::compile(&source);
    let defined: HashSet<String> = base_model
        .outline()
        .streams
        .into_iter()
        .map(|stream| stream.name)
        .collect();
    let mut names = HashSet::new();
    let mut bindings = Vec::new();
    for argument in binding_args {
        let Some((name, value)) = argument.split_once('=') else {
            eprintln!("invalid --bind `{argument}`: expected NAME=VALUE");
            return ExitCode::from(2);
        };
        if !is_simple_name(name)
            || value.trim().is_empty()
            || value.contains('\r')
            || value.contains('\n')
        {
            eprintln!(
                "invalid --bind `{argument}`: NAME must be one simple ISN name and VALUE must be single-line"
            );
            return ExitCode::from(2);
        }
        if !names.insert(name.to_owned()) {
            eprintln!("duplicate --bind for `{name}`");
            return ExitCode::from(2);
        }
        if defined.contains(name) {
            eprintln!("cannot bind `{name}`: it is already defined in {path}");
            return ExitCode::from(2);
        }

        let (_, value_diagnostics) = parse_value(value);
        if !value_diagnostics.is_empty() {
            eprintln!("invalid --bind `{argument}`: VALUE must be one ISN value");
            eprintln!(
                "{}",
                render_all(&value_diagnostics, &Source::new("--bind VALUE", value))
            );
            return ExitCode::from(2);
        }
        let declaration = format!("{name}: {value}");
        let (_, diagnostics) = compile(&declaration);
        if diagnostics
            .iter()
            .any(|diagnostic| diagnostic.severity == isn::diag::Severity::Error)
        {
            eprintln!("invalid --bind `{argument}`:");
            eprintln!(
                "{}",
                render_all(&diagnostics, &Source::new("--bind", &declaration))
            );
            return ExitCode::from(2);
        }
        bindings.push(Binding {
            argument: argument.clone(),
            name: name.to_owned(),
            value: value.to_owned(),
        });
    }

    let mut program_source = source.clone();
    if !bindings.is_empty()
        && !program_source.ends_with('\n') && !program_source.ends_with('\r') {
            program_source.push('\n');
        }
    let mut binding_lines = Vec::new();
    for binding in &bindings {
        let line = Source::new(path, &program_source).line(program_source.len());
        binding_lines.push((line, binding.argument.clone()));
        program_source.push_str(&format!("{}: {}\n", binding.name, binding.value));
    }

    let response = respond(&Request {
        source: program_source,
        query: Some(query.to_owned()),
        at: Some(at),
        budget,
        ..Request::default()
    });
    let has_error_diagnostic = response
        .diagnostics
        .iter()
        .any(|diagnostic| diagnostic.severity == Severity::Error);
    let has_warning_diagnostic = response
        .diagnostics
        .iter()
        .any(|diagnostic| diagnostic.severity == Severity::Warning);
    if has_error_diagnostic {
        report_api_diagnostics(path, &binding_lines, &response.diagnostics);
        return ExitCode::from(1);
    }
    if has_warning_diagnostic {
        report_api_diagnostics(path, &binding_lines, &response.diagnostics);
    }
    let Some(reading) = response.reading else {
        eprintln!("read produced no result and no diagnostic");
        return ExitCode::from(1);
    };
    let Some(display) = response.display else {
        eprintln!("read produced no display and no diagnostic");
        return ExitCode::from(1);
    };
    println!("{display}");
    print_provenance(path, &binding_lines, &reading, "");
    if contains_read_error(&reading) {
        return ExitCode::from(1);
    }
    ExitCode::SUCCESS
}

fn is_simple_name(name: &str) -> bool {
    let (tokens, diagnostics) = lex(name);
    diagnostics.is_empty()
        && matches!(
            tokens.as_slice(),
            [token, eof]
                if token.kind == Tok::Name
                    && token.text == name
                    && eof.kind == Tok::Eof
                    && eof.span.start == name.len()
        )
}

fn contains_read_error(reading: &Reading) -> bool {
    match reading {
        Reading::Error { .. } => true,
        Reading::Value {
            value: Value::Block { entries },
            ..
        } => entries
            .iter()
            .any(|entry| contains_read_error(&entry.reading)),
        Reading::Cases { cases } => cases.iter().any(|case| contains_read_error(&case.reading)),
        Reading::Gap { .. }
        | Reading::Undefined { .. }
        | Reading::Unknown { .. }
        | Reading::Unfinished { .. }
        | Reading::Depends { .. }
        | Reading::Value { .. } => false,
    }
}

fn read_options(options: &[&str]) -> Result<(String, Option<u64>, Vec<String>), String> {
    let mut at = None;
    let mut budget = None;
    let mut budget_seen = false;
    let mut bindings = Vec::new();
    let mut index = 0;
    while index < options.len() {
        match options[index] {
            "--at" => {
                if at.is_some() {
                    return Err("`--at` may be given only once".into());
                }
                index += 1;
                let Some(value) = options.get(index) else {
                    return Err("`--at` needs a coordinate".into());
                };
                at = Some((*value).to_owned());
            }
            "--bind" => {
                index += 1;
                let Some(value) = options.get(index) else {
                    return Err("`--bind` needs NAME=VALUE".into());
                };
                bindings.push((*value).to_owned());
            }
            "--budget" => {
                if budget_seen {
                    return Err("`--budget` may be given only once".into());
                }
                budget_seen = true;
                index += 1;
                let Some(value) = options.get(index) else {
                    return Err("`--budget` needs a nonnegative integer".into());
                };
                if value.is_empty() || !value.bytes().all(|byte| byte.is_ascii_digit()) {
                    return Err("`--budget` must be a nonnegative integer".into());
                }
                budget =
                    Some(value.parse::<u64>().map_err(|_| {
                        "`--budget` is too large for an unsigned integer".to_owned()
                    })?);
            }
            option => return Err(format!("unexpected read option `{option}`")),
        }
        index += 1;
    }
    at.map(|at| (at, budget, bindings))
        .ok_or_else(|| "`isn read` requires `--at T`".into())
}

fn report_api_diagnostics(
    path: &str,
    binding_lines: &[(usize, String)],
    diagnostics: &[ApiDiagnostic],
) {
    for diagnostic in diagnostics {
        eprintln!("{:?}: {}", diagnostic.severity, diagnostic.message);
        for label in &diagnostic.labels {
            eprintln!(
                "  {}: {}",
                span_location(path, binding_lines, label.span),
                label.text
            );
        }
        for note in &diagnostic.notes {
            eprintln!("  {note}");
        }
    }
}

fn span_location(path: &str, binding_lines: &[(usize, String)], span: Span) -> String {
    match span.origin {
        Origin::Source => {
            if let Some((_, argument)) = binding_lines.iter().find(|(line, _)| *line == span.line) {
                format!("--bind {argument}")
            } else {
                format!("{path}:{}:{}", span.line, span.col)
            }
        }
        Origin::Query => format!("query:{}:{}", span.line, span.col),
        Origin::At => format!("--at:{}:{}", span.line, span.col),
    }
}

fn print_provenance(path: &str, binding_lines: &[(usize, String)], reading: &Reading, key: &str) {
    let show = |label: &str, span: Span| {
        let subject = if label.is_empty() {
            "value".to_owned()
        } else {
            label.to_owned()
        };
        println!(
            "  {subject} from {}",
            span_location(path, binding_lines, span)
        );
    };
    match reading {
        Reading::Value {
            value: Value::Block { entries },
            from,
        } => {
            if let Some(span) = from {
                show(key, *span);
            }
            for entry in entries {
                let child = if key.is_empty() {
                    entry.key.clone()
                } else {
                    format!("{key}.{}", entry.key)
                };
                print_provenance(path, binding_lines, &entry.reading, &child);
            }
        }
        Reading::Value {
            from: Some(span), ..
        }
        | Reading::Undefined { from: span } => show(key, *span),
        Reading::Unknown { endpoint } => println!(
            "  coverage is unknown at {}",
            span_location(path, binding_lines, *endpoint)
        ),
        Reading::Error {
            message,
            span,
            label,
            notes,
        } => {
            eprintln!("error: {message}");
            if let Some(span) = span {
                eprintln!("  {}: {label}", span_location(path, binding_lines, *span));
            }
            for note in notes {
                eprintln!("  {note}");
            }
        }
        Reading::Cases { cases } => {
            for case in cases {
                println!(
                    "  when {}:",
                    case.when
                        .iter()
                        .map(|condition| condition.display.as_str())
                        .collect::<Vec<_>>()
                        .join(" and ")
                );
                print_provenance(path, binding_lines, &case.reading, key);
            }
        }
        Reading::Gap { stream, at } => println!("  `{stream}` has no value at {at}"),
        Reading::Unfinished { steps } => println!("  read unfinished after {steps} steps"),
        Reading::Depends { names } => println!("  depends on {}", names.join(", ")),
        Reading::Value { from: None, .. } => {}
    }
}

/// Answers one request from standard input (docs/json.md). Diagnostics are part of the answer, so
/// only a request that cannot be read fails.
fn json() -> ExitCode {
    let mut text = String::new();
    if let Err(e) = std::io::stdin().read_to_string(&mut text) {
        eprintln!("cannot read the request: {e}");
        return ExitCode::from(2);
    }
    let req: Request = match serde_json::from_str(&strip_bom(text)) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("invalid request: {e}");
            return ExitCode::from(2);
        }
    };
    println!(
        "{}",
        serde_json::to_string(&respond(&req)).expect("a response serializes")
    );
    ExitCode::SUCCESS
}

#[cfg(test)]
mod read_status_tests {
    use super::*;
    use isn::api::{Case, Keyed};

    fn error() -> Reading {
        Reading::Error {
            message: "read failed".into(),
            span: None,
            label: String::new(),
            notes: Vec::new(),
        }
    }

    #[test]
    fn errors_propagate_through_cases_and_blocks_but_unfinished_is_not_an_error() {
        let cases = Reading::Cases {
            cases: vec![Case {
                when: Vec::new(),
                reading: error(),
            }],
        };
        assert!(contains_read_error(&cases));

        let block = Reading::Value {
            value: Value::Block {
                entries: vec![Keyed {
                    key: "nested".into(),
                    reading: cases,
                }],
            },
            from: None,
        };
        assert!(contains_read_error(&block));
        assert!(!contains_read_error(&Reading::Unfinished { steps: 3 }));
    }
}
