use isn::api::{Request, respond};
use isn::desugar::compile;
use isn::diag::{Source, render_all};
use std::io::Read;
use std::process::ExitCode;

const USAGE: &str = "usage: isn check FILE\n       isn json < REQUEST\n       isn --help | --version";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.iter().map(String::as_str).collect::<Vec<_>>().as_slice() {
        ["check", path] => check(path),
        ["json"] => json(),
        ["help" | "--help" | "-h"] => {
            println!("{USAGE}");
            ExitCode::SUCCESS
        }
        ["--version" | "-V"] => {
            println!("isn {}", env!("CARGO_PKG_VERSION"));
            ExitCode::SUCCESS
        }
        [] | ["check"] => usage(),
        [cmd, ..] if !matches!(*cmd, "check" | "json") => {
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
    if diags.is_empty() {
        return ExitCode::SUCCESS;
    }
    println!("{}", render_all(&diags, &Source::new(path, &text)));
    ExitCode::from(1)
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
    println!("{}", serde_json::to_string(&respond(&req)).expect("a response serializes"));
    ExitCode::SUCCESS
}
