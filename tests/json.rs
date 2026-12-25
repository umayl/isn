//! The JSON boundary: docs/json.md is checked against the reader, and the command line against
//! docs/json.md VIII.

use isn::api::{Coordinate, Model, Request, respond};
use serde_json::Value;
use std::io::Write;
use std::process::{Command, Output, Stdio};

/// The body of every ```json fence, with the line it starts on.
fn json_fences(text: &str) -> Vec<(usize, String)> {
    let mut fences = Vec::new();
    let mut lines = text.lines().enumerate();
    while let Some((i, line)) = lines.next() {
        if line.trim_end() == "```json" {
            let body: Vec<&str> = lines.by_ref().map(|(_, l)| l).take_while(|l| l.trim_end() != "```").collect();
            fences.push((i + 2, body.join("\n")));
        }
    }
    fences
}

#[test]
fn every_response_in_docs_json_is_the_real_one() {
    let text = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/json.md")).unwrap();
    let fences = json_fences(&text);
    let mut fences = fences.iter();
    let mut pairs = 0;
    while let Some((line, body)) = fences.next() {
        let v: Value = serde_json::from_str(body).unwrap_or_else(|e| panic!("docs/json.md:{line}: {e}"));
        if v.get("source").is_none() {
            continue;
        }
        let req: Request = serde_json::from_value(v).unwrap_or_else(|e| panic!("docs/json.md:{line}: {e}"));
        let (line, body) = fences.next().unwrap_or_else(|| panic!("docs/json.md:{line}: no response after the request"));
        let want: Value = serde_json::from_str(body).unwrap_or_else(|e| panic!("docs/json.md:{line}: {e}"));
        let got = serde_json::to_value(respond(&req)).unwrap();
        assert_eq!(got, want, "docs/json.md:{line}: the response differs");
        pairs += 1;
    }
    assert!(pairs > 0, "docs/json.md has no request");
}

#[test]
fn read_many_gives_what_read_gives_in_order() {
    let model = Model::compile(
        "ball(x_t) {\n    [x_t => x_t + 2_t] : { velocity: falling },\n    [x_t + 2_t =>] : { velocity: speed, mass: empty },\n    [x_t + 2_t] : { velocity: stopped },\n}\n",
    );
    assert!(model.diagnostics().is_empty());
    let ball = model.query("ball(0_t)").unwrap();
    let at: Vec<Coordinate> = (-40..200).filter_map(|i| Coordinate::ratio(i, 20)).collect();
    let many = ball.read_many(&at, Some(1000));
    let one: Vec<_> = at.iter().map(|c| ball.read(c, Some(1000))).collect();
    assert_eq!(many, one);
}

fn isn(args: &[&str], stdin: &[u8]) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_isn"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(stdin).unwrap();
    child.wait_with_output().unwrap()
}

#[test]
fn json_skips_a_byte_order_mark_and_refuses_an_unknown_field() {
    let request = "\u{feff}{\"source\": \"x() {\\n    [⇒] : 1,\\n}\\n\", \"query\": \"x\", \"at\": \"0\"}";
    let ok = isn(&["json"], request.as_bytes());
    assert_eq!(ok.status.code(), Some(0));
    let resp: Value = serde_json::from_slice(&ok.stdout).unwrap();
    assert_eq!(resp["display"], "1");

    let bad = isn(&["json"], br#"{"source": "", "budjet": 10}"#);
    assert_eq!(bad.status.code(), Some(2));
    assert!(bad.stdout.is_empty());
    assert!(String::from_utf8(bad.stderr).unwrap().starts_with("invalid request: unknown field `budjet`"));
}

#[test]
fn help_and_version_answer_on_stdout() {
    for flag in ["--help", "-h", "help"] {
        let out = isn(&[flag], b"");
        assert_eq!(out.status.code(), Some(0));
        assert!(String::from_utf8(out.stdout).unwrap().starts_with("usage: isn check FILE"));
    }
    let out = isn(&["--version"], b"");
    assert_eq!(out.status.code(), Some(0));
    assert_eq!(String::from_utf8(out.stdout).unwrap().trim(), format!("isn {}", env!("CARGO_PKG_VERSION")));
}

#[test]
fn check_reports_errors_found_after_parsing() {
    let path = std::env::temp_dir().join(format!("isn-check-{}.isn", std::process::id()));
    std::fs::write(&path, "x() {\n    [=>] : 1,\n}\nx() {\n    [=>] : 2,\n}\n").unwrap();
    let out = isn(&["check", path.to_str().unwrap()], b"");
    std::fs::remove_file(&path).unwrap();
    assert_eq!(out.status.code(), Some(1));
    assert!(String::from_utf8(out.stdout).unwrap().contains("`x` is defined twice"));
}
