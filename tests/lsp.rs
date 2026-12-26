use isn::api::{Request, respond};
use serde_json::{Value, json};
use std::io::{BufRead, BufReader, Read, Write};
use std::process::{Command, Stdio};

fn frame(value: &Value) -> Vec<u8> {
    let bytes = serde_json::to_vec(value).unwrap();
    let mut result = format!("Content-Length: {}\r\n\r\n", bytes.len()).into_bytes();
    result.extend(bytes);
    result
}

fn request(id: i32, method: &str, params: Value) -> Value {
    json!({"jsonrpc":"2.0","id":id,"method":method,"params":params})
}

fn notification(method: &str, params: Value) -> Value {
    json!({"jsonrpc":"2.0","method":method,"params":params})
}

fn run(frames: Vec<Vec<u8>>) -> (Vec<Value>, i32) {
    let mut child = Command::new(env!("CARGO_BIN_EXE_isn"))
        .arg("lsp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    for frame in frames {
        stdin.write_all(&frame).unwrap();
    }
    drop(stdin);
    let out = child.wait_with_output().unwrap();
    let mut bytes = &out.stdout[..];
    let mut messages = Vec::new();
    while !bytes.is_empty() {
        let header_end = bytes
            .windows(4)
            .position(|w| w == b"\r\n\r\n")
            .expect("framed output");
        let header = std::str::from_utf8(&bytes[..header_end]).unwrap();
        let length: usize = header
            .strip_prefix("Content-Length: ")
            .unwrap()
            .parse()
            .unwrap();
        bytes = &bytes[header_end + 4..];
        messages.push(serde_json::from_slice(&bytes[..length]).unwrap());
        bytes = &bytes[length..];
    }
    (messages, out.status.code().unwrap())
}

fn init() -> Value {
    request(1, "initialize", json!({"capabilities":{}}))
}
fn shutdown() -> Value {
    request(99, "shutdown", Value::Null)
}
fn exit() -> Value {
    notification("exit", Value::Null)
}
fn range(line: usize, start: usize, end: usize) -> Value {
    json!({"start":{"line":line,"character":start},"end":{"line":line,"character":end}})
}

#[test]
fn quick_fixes_are_current_versioned_and_range_filtered() {
    let uri = "file:///fix.isn";
    let init = request(1, "initialize", json!({"capabilities":{"workspace":{"workspaceEdit":{"documentChanges":true}},"textDocument":{"codeAction":{"codeActionLiteralSupport":{"codeActionKind":{"valueSet":["quickfix"]}}}}}}));
    let action = |id, range, only: Value| request(id, "textDocument/codeAction", json!({
        "textDocument":{"uri":uri},"range":range,"context":{"diagnostics":[],"only":only}
    }));
    let (messages, status) = run(vec![
        frame(&init),
        frame(&notification("textDocument/didOpen", json!({"textDocument":{"uri":uri,"version":1,"text":"\u{feff}😀 x: 1 × 2 ⋅ 3 ÷ 4 // ×"}}))),
        frame(&action(2, range(0, 9, 9), json!(["quickfix"]))),
        frame(&action(3, range(0, 13, 14), json!(["quickfix"]))),
        frame(&action(4, range(0, 17, 18), json!(["quickfix"]))),
        frame(&action(5, range(0, 1, 3), json!(["quickfix"]))),
        frame(&action(6, range(0, 9, 10), json!(["refactor"]))),
        frame(&action(11, range(0, 9, 10), json!([""]))),
        frame(&notification("textDocument/didChange", json!({"textDocument":{"uri":uri,"version":2},"contentChanges":[{"text":"x: 1 ÷ 2"}]}))),
        frame(&action(7, range(0, 5, 6), json!(["quickfix"]))),
        frame(&notification("textDocument/didChange", json!({"textDocument":{"uri":uri,"version":3},"contentChanges":[{"range":range(0, 1, 2),"rangeLength":99,"text":"bad"}]}))),
        frame(&action(8, range(0, 5, 6), json!(["quickfix"]))),
        frame(&notification("textDocument/didChange", json!({"textDocument":{"uri":uri,"version":4},"contentChanges":[{"text":"x: 1 × 2"}]}))),
        frame(&action(9, range(0, 5, 6), json!(["quickfix"]))),
        frame(&notification("textDocument/didClose", json!({"textDocument":{"uri":uri}}))),
        frame(&action(10, range(0, 5, 6), json!(["quickfix"]))),
        frame(&shutdown()), frame(&exit()),
    ]);
    assert_eq!(status, 0);
    let get = |id| messages.iter().find(|m| m["id"] == id).unwrap();
    assert_eq!(get(1)["result"]["capabilities"]["codeActionProvider"]["codeActionKinds"], json!(["quickfix"]));
    for (id, pos, replacement) in [(2, 9, "*"), (3, 13, "*"), (4, 17, "/")] {
        let edit = &get(id)["result"][0]["edit"]["documentChanges"][0];
        assert_eq!(edit["textDocument"], json!({"uri":uri,"version":1}));
        assert_eq!(edit["edits"][0], json!({"range":range(0,pos,pos+1),"newText":replacement}));
    }
    assert_eq!(get(5)["result"], json!([]));
    assert_eq!(get(6)["result"], json!([]));
    assert_eq!(get(11)["result"], get(2)["result"]);
    assert_eq!(get(7)["result"][0]["edit"]["documentChanges"][0]["textDocument"]["version"], 2);
    assert_eq!(get(7)["result"][0]["edit"]["documentChanges"][0]["edits"][0]["newText"], "/");
    assert_eq!(get(8)["result"], json!([]));
    assert_eq!(get(9)["result"][0]["edit"]["documentChanges"][0]["textDocument"]["version"], 4);
    assert_eq!(get(10)["error"]["code"], -32602);
}

#[test]
fn quick_fixes_require_versioned_edit_support() {
    let uri = "file:///fix.isn";
    let (messages, status) = run(vec![
        frame(&init()),
        frame(&notification("textDocument/didOpen", json!({"textDocument":{"uri":uri,"version":1,"text":"x: 1 × 2"}}))),
        frame(&request(2, "textDocument/codeAction", json!({"textDocument":{"uri":uri},"range":range(0,5,6),"context":{"diagnostics":[]}}))),
        frame(&shutdown()), frame(&exit()),
    ]);
    assert_eq!(status, 0);
    assert!(messages[0]["result"]["capabilities"].get("codeActionProvider").is_none());
    assert_eq!(messages.iter().find(|m| m["id"] == 2).unwrap()["result"], json!([]));
}

#[test]
fn quick_fixes_ignore_comments_strings_and_unsynchronized_documents() {
    let uri = "file:///fix.isn";
    let init = request(1, "initialize", json!({"capabilities":{"workspace":{"workspaceEdit":{"documentChanges":true}},"textDocument":{"codeAction":{"codeActionLiteralSupport":{"codeActionKind":{"valueSet":["quickfix"]}}}}}}));
    let action = |id, range| request(id, "textDocument/codeAction", json!({
        "textDocument":{"uri":uri},"range":range,"context":{"diagnostics":[]}
    }));
    let (messages, status) = run(vec![
        frame(&init),
        frame(&notification("textDocument/didOpen", json!({"textDocument":{"uri":uri,"version":1,"text":"// ×\r\n\"÷\" ×"}}))),
        frame(&action(2, range(0, 3, 4))),
        frame(&action(3, range(1, 1, 2))),
        frame(&action(4, range(1, 4, 5))),
        frame(&notification("textDocument/didChange", json!({"textDocument":{"uri":uri,"version":3},"contentChanges":[{"range":range(0,0,1),"rangeLength":100,"text":""}]}))),
        frame(&notification("textDocument/didChange", json!({"textDocument":{"uri":uri,"version":4},"contentChanges":[{"range":range(0,0,0),"text":" "}]}))),
        frame(&action(5, range(1,4,5))),
        frame(&notification("textDocument/didChange", json!({"textDocument":{"uri":uri,"version":2},"contentChanges":[{"text":"x: 1 ÷ 2"}]}))),
        frame(&action(6, range(1,4,5))),
        frame(&notification("textDocument/didChange", json!({"textDocument":{"uri":uri,"version":5},"contentChanges":[{"text":"x: 1 ÷ 2"}]}))),
        frame(&action(7, range(0,5,6))),
        frame(&shutdown()), frame(&exit()),
    ]);
    assert_eq!(status, 0);
    let get = |id| messages.iter().find(|m| m["id"] == id).unwrap();
    assert_eq!(get(2)["result"], json!([]));
    assert_eq!(get(3)["result"], json!([]));
    assert_eq!(get(4)["result"][0]["edit"]["documentChanges"][0]["edits"][0]["range"], range(1,4,5));
    assert_eq!(get(5)["result"], json!([]));
    assert_eq!(get(6)["result"], json!([]));
    assert_eq!(get(7)["result"][0]["edit"]["documentChanges"][0]["textDocument"]["version"], 5);
}

#[test]
fn lifecycle_and_errors_are_framed_and_recoverable() {
    let invalid = b"Content-Length: 1\r\n\r\n{".to_vec();
    let (messages, status) = run(vec![
        frame(&request(0, "textDocument/hover", json!({}))),
        invalid,
        frame(&init()),
        frame(&request(2, "unknown/method", json!({}))),
        frame(&shutdown()),
        frame(&request(3, "unknown/method", json!({}))),
        frame(&exit()),
    ]);
    assert_eq!(status, 0);
    assert_eq!(messages[0]["error"]["code"], -32002);
    assert_eq!(messages[1]["error"]["code"], -32700);
    assert_eq!(
        messages[2]["result"]["capabilities"]["textDocumentSync"]["change"],
        2
    );
    assert_eq!(
        messages[2]["result"]["capabilities"]["positionEncoding"],
        "utf-16"
    );
    assert_eq!(messages[3]["error"]["code"], -32601);
    assert_eq!(messages[4]["result"], Value::Null);
    assert_eq!(messages[5]["error"]["code"], -32600);
    let (_, status) = run(vec![frame(&init()), frame(&exit())]);
    assert_eq!(status, 1);
}

#[test]
fn malformed_frame_terminates_without_corrupting_stdout() {
    let (messages, status) = run(vec![b"Content-Length: nope\r\n\r\n".to_vec()]);
    assert_eq!(status, 1);
    assert!(messages.is_empty());
}

#[test]
fn responds_to_fragmented_headers_and_bodies_without_eof() {
    let mut child = Command::new(env!("CARGO_BIN_EXE_isn"))
        .arg("lsp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let init = frame(&init());
    for chunk in init.chunks(3) {
        stdin.write_all(chunk).unwrap();
        stdin.flush().unwrap();
    }
    let mut output = BufReader::new(child.stdout.take().unwrap());
    let mut header = String::new();
    output.read_line(&mut header).unwrap();
    let length: usize = header
        .trim_end()
        .strip_prefix("Content-Length: ")
        .unwrap()
        .parse()
        .unwrap();
    let mut blank = String::new();
    output.read_line(&mut blank).unwrap();
    assert_eq!(blank, "\r\n");
    let mut body = vec![0; length];
    output.read_exact(&mut body).unwrap();
    let response: Value = serde_json::from_slice(&body).unwrap();
    assert_eq!(response["id"], 1);
    stdin.write_all(&frame(&shutdown())).unwrap();
    stdin.write_all(&frame(&exit())).unwrap();
    drop(stdin);
    assert!(child.wait().unwrap().success());
}

#[test]
fn lone_cr_positions_and_independent_documents() {
    let a = "file:///a.isn";
    let b = "file:///b.isn";
    let text = "x() { [=>]: 1, }\r@";
    let (messages, status) = run(vec![
        frame(&init()),
        frame(&notification(
            "textDocument/didOpen",
            json!({"textDocument":{"uri":a,"version":1,"text":text}}),
        )),
        frame(&notification(
            "textDocument/didOpen",
            json!({"textDocument":{"uri":b,"version":5,"text":"@"}}),
        )),
        frame(&notification(
            "textDocument/didChange",
            json!({"textDocument":{"uri":a,"version":2},"contentChanges":[
                {"range":range(1,0,1),"text":""}
            ]}),
        )),
        frame(&notification(
            "textDocument/didClose",
            json!({"textDocument":{"uri":a}}),
        )),
        frame(&notification(
            "textDocument/didChange",
            json!({"textDocument":{"uri":b,"version":6},"contentChanges":[{"text":""}]}),
        )),
        frame(&shutdown()),
        frame(&exit()),
    ]);
    assert_eq!(status, 0);
    let published: Vec<_> = messages
        .iter()
        .filter(|m| m["method"] == "textDocument/publishDiagnostics")
        .collect();
    assert_eq!(published.len(), 5);
    let a_initial = published[0]["params"]["diagnostics"].as_array().unwrap();
    assert!(
        a_initial
            .iter()
            .any(|d| d["range"]["start"] == json!({"line":1,"character":0}))
    );
    assert_eq!(published[2]["params"]["version"], 2);
    assert_eq!(published[2]["params"]["diagnostics"], json!([]));
    assert_eq!(published[3]["params"]["uri"], a);
    assert_eq!(published[4]["params"]["uri"], b);
    assert_eq!(published[4]["params"]["version"], 6);
}

#[test]
fn bom_is_an_encoding_artifact_but_positions_stay_in_editor_text() {
    let uri = "file:///bom.isn";
    let (messages, status) = run(vec![
        frame(&init()),
        frame(&notification(
            "textDocument/didOpen",
            json!({"textDocument":{"uri":uri,"version":1,"text":"\u{feff}@"}}),
        )),
        frame(&notification(
            "textDocument/didChange",
            json!({"textDocument":{"uri":uri,"version":2},"contentChanges":[{"range":range(0,1,2),"text":"x() { [=>]: 1, }"}]}),
        )),
        frame(&shutdown()),
        frame(&exit()),
    ]);
    assert_eq!(status, 0);
    let published: Vec<_> = messages
        .iter()
        .filter(|m| m["method"] == "textDocument/publishDiagnostics")
        .collect();
    assert_eq!(
        published[0]["params"]["diagnostics"][0]["range"]["start"],
        json!({"line":0,"character":1})
    );
    assert_eq!(published[1]["params"]["diagnostics"], json!([]));
}

#[test]
fn positions_past_line_end_are_clamped() {
    let uri = "file:///clamped.isn";
    let (messages, status) = run(vec![
        frame(&init()),
        frame(&notification(
            "textDocument/didOpen",
            json!({"textDocument":{"uri":uri,"version":1,"text":""}}),
        )),
        frame(&notification(
            "textDocument/didChange",
            json!({"textDocument":{"uri":uri,"version":2},"contentChanges":[{"range":range(0,200,300),"text":"@"}]}),
        )),
        frame(&shutdown()),
        frame(&exit()),
    ]);
    assert_eq!(status, 0);
    let change = messages
        .iter()
        .find(|m| m.pointer("/params/version") == Some(&json!(2)))
        .unwrap();
    assert_eq!(
        change["params"]["diagnostics"][0]["range"]["start"],
        json!({"line":0,"character":0})
    );
}

#[test]
fn changes_are_ordered_versioned_atomic_and_utf16() {
    let uri = "file:///editor.isn";
    let original = "😀x() {\r\n  [=>] : 1,\r\n}\r\n";
    let final_text = "x() {\r\n  [=>] : 2,\r\n}\r\n";
    let (messages, status) = run(vec![
        frame(&init()),
        frame(&notification(
            "textDocument/didOpen",
            json!({"textDocument":{"uri":uri,"languageId":"isn","version":1,"text":original}}),
        )),
        // Splitting the surrogate pair invalidates the entire batch.
        frame(&notification(
            "textDocument/didChange",
            json!({"textDocument":{"uri":uri,"version":2},"contentChanges":[
                {"range":range(0, 0, 2),"text":""},{"range":range(0, 1, 2),"text":"bad"},{"range":range(99, 0, 0),"text":"!"}
            ]}),
        )),
        frame(&notification(
            "textDocument/didChange",
            json!({"textDocument":{"uri":uri,"version":3},"contentChanges":[
                {"range":range(0, 1, 2),"text":""}
            ]}),
        )),
        frame(&notification(
            "textDocument/didChange",
            json!({"textDocument":{"uri":uri,"version":4},"contentChanges":[
                {"range":range(0, 0, 2),"rangeLength":2,"text":""},
                {"range":range(1, 9, 10),"text":"2"}
            ]}),
        )),
        frame(&notification(
            "textDocument/didChange",
            json!({"textDocument":{"uri":uri,"version":3},"contentChanges":[{"text":"@"}]}),
        )),
        frame(&notification(
            "textDocument/didClose",
            json!({"textDocument":{"uri":uri}}),
        )),
        frame(&shutdown()),
        frame(&exit()),
    ]);
    assert_eq!(status, 0);
    let published: Vec<_> = messages
        .iter()
        .filter(|m| m["method"] == "textDocument/publishDiagnostics")
        .collect();
    assert_eq!(published.len(), 3);
    assert_eq!(published[0]["params"]["version"], 1);
    assert_eq!(published[1]["params"]["version"], 4);
    assert_eq!(published[2]["params"]["diagnostics"], json!([]));
    let expected = respond(&Request {
        source: final_text.into(),
        ..Default::default()
    });
    let actual = published[1]["params"]["diagnostics"].as_array().unwrap();
    assert_eq!(actual.len(), expected.diagnostics.len());
    for (got, expected) in actual.iter().zip(expected.diagnostics) {
        assert_eq!(got["code"], expected.code);
    }
}

#[test]
fn full_replacement_and_unicode_diagnostics_match_core() {
    let uri = "file:///unicode.isn";
    let text = "😀 @";
    let response = respond(&Request {
        source: text.into(),
        ..Default::default()
    });
    assert!(!response.diagnostics.is_empty());
    let (messages, status) = run(vec![
        frame(&init()),
        frame(&notification(
            "textDocument/didOpen",
            json!({"textDocument":{"uri":uri,"version":10,"text":""}}),
        )),
        frame(&notification(
            "textDocument/didChange",
            json!({"textDocument":{"uri":uri,"version":11},"contentChanges":[{"text":text}]}),
        )),
        frame(&shutdown()),
        frame(&exit()),
    ]);
    assert_eq!(status, 0);
    let diagnostics = messages
        .iter()
        .find(|m| m.pointer("/params/version") == Some(&json!(11)))
        .unwrap()["params"]["diagnostics"]
        .as_array()
        .unwrap();
    assert_eq!(diagnostics.len(), response.diagnostics.len());
    for (actual, expected) in diagnostics.iter().zip(response.diagnostics) {
        assert_eq!(actual["code"], expected.code);
        let span = &expected
            .labels
            .iter()
            .find(|l| l.primary)
            .or_else(|| expected.labels.first())
            .unwrap()
            .span;
        assert_eq!(
            actual["range"],
            json!({"start":{"line":span.line-1,"character":span.col-1},"end":{"line":span.end_line-1,"character":span.end_col-1}})
        );
    }
}

#[test]
fn semantic_tokens_follow_shared_api_when_available() {
    let uri = "file:///tokens.isn";
    let source = "speed() { [0_t => 10_t]: 1, [0_t => 10_t]: 2 }\r";
    let text = format!("\u{feff}{source}");
    let api_request: Result<Request, _> =
        serde_json::from_value(json!({"source":source,"semantic_tokens":true}));
    if std::env::var_os("ISN_EXPECT_SEMANTIC").is_some() {
        assert!(api_request.is_ok(), "semantic core was not compiled");
    }
    let (messages, status) = run(vec![
        frame(&init()),
        frame(&notification(
            "textDocument/didOpen",
            json!({"textDocument":{"uri":uri,"version":1,"text":text}}),
        )),
        frame(&request(
            5,
            "textDocument/semanticTokens/full",
            json!({"textDocument":{"uri":uri}}),
        )),
        frame(&shutdown()),
        frame(&exit()),
    ]);
    assert_eq!(status, 0);
    let capabilities = &messages[0]["result"]["capabilities"];
    let result = messages.iter().find(|m| m["id"] == 5).unwrap();
    let Ok(req) = api_request else {
        assert!(capabilities.get("semanticTokensProvider").is_none());
        assert_eq!(result["error"]["code"], -32601);
        return;
    };
    let response = serde_json::to_value(respond(&req)).unwrap();
    let tokens = response["semantic_tokens"].as_array().unwrap();
    assert!(!tokens.is_empty());
    let legend = capabilities["semanticTokensProvider"]["legend"]["tokenTypes"]
        .as_array()
        .unwrap();
    let modifiers = capabilities["semanticTokensProvider"]["legend"]["tokenModifiers"]
        .as_array()
        .unwrap();
    let mut expected = Vec::new();
    let (mut prev_line, mut prev_char) = (0, 0);
    for token in tokens {
        let line = token["span"]["start"]["line"].as_u64().unwrap();
        let shift = u64::from(line == 0);
        let character = token["span"]["start"]["character"].as_u64().unwrap() + shift;
        let end = token["span"]["end"]["character"].as_u64().unwrap() + shift;
        let kind = legend.iter().position(|k| k == &token["kind"]).unwrap() as u64;
        let mask: u64 = token["modifiers"]
            .as_array()
            .unwrap()
            .iter()
            .map(|m| 1u64 << modifiers.iter().position(|x| x == m).unwrap())
            .sum();
        expected.extend([
            line - prev_line,
            if line == prev_line {
                character - prev_char
            } else {
                character
            },
            end - character,
            kind,
            mask,
        ]);
        prev_line = line;
        prev_char = character;
    }
    assert_eq!(result["result"]["data"], json!(expected));
}

#[test]
fn malformed_coordinate_setting_warns_without_terminating_server() {
    let (messages, status) = run(vec![
        frame(&request(
            1,
            "initialize",
            json!({"capabilities":{},"initializationOptions":{"hoverCoordinate":12}}),
        )),
        frame(&notification(
            "workspace/didChangeConfiguration",
            json!({"settings":{"isn":{"hoverCoordinate":true}}}),
        )),
        frame(&shutdown()),
        frame(&exit()),
    ]);
    assert_eq!(status, 0);
    assert_eq!(
        messages
            .iter()
            .filter(|m| m["method"] == "window/showMessage")
            .count(),
        2
    );
}

#[test]
fn coordinate_expressions_are_validated_when_documents_are_available() {
    let uri = "file:///validation.isn";
    let change = |value: &str| {
        notification(
            "workspace/didChangeConfiguration",
            json!({"settings":{"isn":{"hoverCoordinate":value}}}),
        )
    };
    let (messages, status) = run(vec![
        frame(&request(
            1,
            "initialize",
            json!({"capabilities":{},"initializationOptions":{"hoverCoordinate":"@"}}),
        )),
        frame(&notification(
            "textDocument/didOpen",
            json!({"textDocument":{"uri":uri,"version":1,"text":"x() { [=>]: 1 }"}}),
        )),
        frame(&change("2")),
        frame(&change("@")),
        frame(&shutdown()),
        frame(&exit()),
    ]);
    assert_eq!(status, 0);
    assert_eq!(
        messages
            .iter()
            .filter(|m| m["method"] == "window/showMessage")
            .count(),
        2
    );
}

#[test]
fn nonterminating_coordinate_is_bounded_and_reported() {
    let uri = "file:///recursive.isn";
    let source = "s(a_t) { [a_t + 1_t =>] : s(a_t - 1_t), [a_t + 2_t] : 1, }\n";
    let response = respond(&Request {
        source: source.into(),
        query: Some("0".into()),
        at: Some("s(-3_t)".into()),
        budget: Some(10),
        ..Default::default()
    });
    assert!(
        response
            .diagnostics
            .iter()
            .any(|d| d.message.contains("unfinished"))
    );
    let (messages, status) = run(vec![
        frame(&request(
            1,
            "initialize",
            json!({"capabilities":{},"initializationOptions":{"hoverCoordinate":"s(-3_t)"}}),
        )),
        frame(&notification(
            "textDocument/didOpen",
            json!({"textDocument":{"uri":uri,"version":1,"text":source}}),
        )),
        frame(&shutdown()),
        frame(&exit()),
    ]);
    assert_eq!(status, 0);
    assert!(messages.iter().any(|m| m["method"] == "window/showMessage"));
}

#[test]
fn hover_coordinate_must_be_explicit_valid_and_updates_immediately() {
    let source = "speed() { [0_t]: 1, [2_t]: 3 }\nperiod() { [=>]: 2 }\n";
    let uri = "file:///coordinates.isn";
    let position = json!({"textDocument":{"uri":uri},"position":{"line":0,"character":1}});
    let direct = |at: &str| -> Option<Value> {
        let req: Request = serde_json::from_value(
            json!({"source":source,"hover":{"line":0,"character":1,"at":at}}),
        )
        .ok()?;
        Some(serde_json::to_value(respond(&req)).unwrap())
    };
    let Some(zero) = direct("0") else { return };
    let two = direct("2").unwrap();
    let period = direct("period").unwrap();
    assert!(!zero["hover"].is_null() && !two["hover"].is_null() && !period["hover"].is_null());
    assert_ne!(zero["hover"]["display"], two["hover"]["display"]);
    let change = |value: Value| {
        notification(
            "workspace/didChangeConfiguration",
            json!({"settings":{"isn":{"hoverCoordinate":value}}}),
        )
    };
    let (messages, status) = run(vec![
        frame(&init()),
        frame(&notification(
            "textDocument/didOpen",
            json!({"textDocument":{"uri":uri,"version":1,"text":source}}),
        )),
        frame(&request(10, "textDocument/hover", position.clone())),
        frame(&request(11, "textDocument/definition", position.clone())),
        frame(&change(json!("0"))),
        frame(&request(12, "textDocument/hover", position.clone())),
        frame(&change(json!("2"))),
        frame(&request(13, "textDocument/hover", position.clone())),
        frame(&change(json!("period"))),
        frame(&request(18, "textDocument/hover", position.clone())),
        frame(&change(json!("@"))),
        frame(&request(14, "textDocument/hover", position.clone())),
        frame(&request(15, "textDocument/hover", position.clone())),
        frame(&change(Value::Null)),
        frame(&request(16, "textDocument/hover", position.clone())),
        frame(&change(json!("  "))),
        frame(&request(17, "textDocument/hover", position)),
        frame(&shutdown()),
        frame(&exit()),
    ]);
    assert_eq!(status, 0);
    let get = |id| messages.iter().find(|m| m["id"] == id).unwrap();
    assert_eq!(get(10)["result"], Value::Null);
    assert!(!get(11)["result"].is_null());
    assert_eq!(
        get(12)["result"]["contents"]["value"],
        format!("At 0: {}", zero["hover"]["display"].as_str().unwrap())
    );
    assert_eq!(
        get(13)["result"]["contents"]["value"],
        format!("At 2: {}", two["hover"]["display"].as_str().unwrap())
    );
    assert_eq!(
        get(18)["result"]["contents"]["value"],
        format!(
            "At period: {}",
            period["hover"]["display"].as_str().unwrap()
        )
    );
    for id in [14, 15, 16, 17] {
        assert_eq!(get(id)["result"], Value::Null);
    }

    assert_eq!(
        messages
            .iter()
            .filter(|m| m["method"] == "window/showMessage")
            .count(),
        1
    );
}

#[test]
fn hover_and_definition_follow_shared_api_when_available() {
    let source = "speed() {\n [=>] : 1,\n}\n";
    let text = format!("\u{feff}{source}");
    let uri = "file:///hover.isn";
    let core_request: Result<Request, _> =
        serde_json::from_value(json!({"source":source,"hover":{"line":0,"character":1,"at":"0"}}));
    let definition_request: Result<Request, _> =
        serde_json::from_value(json!({"source":source,"definition":{"line":0,"character":1}}));
    if std::env::var_os("ISN_EXPECT_NAVIGATION").is_some() {
        assert!(
            core_request.is_ok() && definition_request.is_ok(),
            "navigation core was not compiled"
        );
    }
    let position = json!({"textDocument":{"uri":uri},"position":{"line":0,"character":2}});
    let (messages, status) = run(vec![
        frame(&request(
            1,
            "initialize",
            json!({"capabilities":{},"initializationOptions":{"hoverCoordinate":"0"}}),
        )),
        frame(&notification(
            "textDocument/didOpen",
            json!({"textDocument":{"uri":uri,"version":1,"text":text}}),
        )),
        frame(&request(6, "textDocument/hover", position.clone())),
        frame(&request(7, "textDocument/definition", position)),
        frame(&shutdown()),
        frame(&exit()),
    ]);
    assert_eq!(status, 0);
    let capabilities = &messages[0]["result"]["capabilities"];
    let hover = messages.iter().find(|m| m["id"] == 6).unwrap();
    let definition = messages.iter().find(|m| m["id"] == 7).unwrap();
    if let Ok(req) = core_request {
        let core = serde_json::to_value(respond(&req)).unwrap();
        assert!(capabilities["hoverProvider"].as_bool().unwrap());
        assert_eq!(
            hover["result"]["contents"]["value"],
            format!("At 0: {}", core["hover"]["display"].as_str().unwrap())
        );
    } else {
        assert!(capabilities.get("hoverProvider").is_none());
        assert_eq!(hover["error"]["code"], -32601);
    }
    if let Ok(req) = definition_request {
        let core = serde_json::to_value(respond(&req)).unwrap();
        assert!(capabilities["definitionProvider"].as_bool().unwrap());
        let span = &core["definition"];
        assert_eq!(definition["result"]["uri"], uri);
        assert_eq!(
            definition["result"]["range"],
            json!({"start":{"line":span["line"].as_u64().unwrap()-1,"character":span["col"].as_u64().unwrap()},"end":{"line":span["end_line"].as_u64().unwrap()-1,"character":span["end_col"].as_u64().unwrap()}})
        );
    } else {
        assert!(capabilities.get("definitionProvider").is_none());
        assert_eq!(definition["error"]["code"], -32601);
    }
}
