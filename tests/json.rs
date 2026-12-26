//! The JSON boundary: docs/json.md is checked against the reader, and the command line against
//! docs/json.md VIII.

use isn::api::{Coordinate, Model, Request, respond};
use serde_json::Value;
use std::io::Write;
use std::process::{Command, Output, Stdio};

#[test]
fn quick_fixes_are_structured_and_limited_to_source_tokens() {
    let source = "😀 x: 1 × 2 ⋅ 3 ÷ 4 · 5 // × ÷\n\"× \\\" ÷\" @ ½";
    let response = respond(&Request { source: source.into(), ..Default::default() });
    let fixes: Vec<_> = response.diagnostics.iter().flat_map(|d| &d.fixes).collect();
    assert_eq!(fixes.len(), 3);
    for (fix, (token, replacement)) in fixes.iter().zip([("×", "*"), ("⋅", "*"), ("÷", "/")]) {
        assert_eq!(&source[fix.span.start..fix.span.end], token);
        assert_eq!(fix.span.origin, isn::api::Origin::Source);
        assert_eq!(fix.replacement, replacement);
    }
    assert_eq!(fixes[0].span.col, 9);
    let json = serde_json::to_value(&response).unwrap();
    assert!(json["diagnostics"].as_array().unwrap().iter().any(|d| d.get("fixes").is_some()));
    assert!(json["diagnostics"].as_array().unwrap().iter().any(|d| d.get("fixes").is_none()));

    for (query, at) in [("1 × 2", "0"), ("1", "1 ÷ 2")] {
        let response = respond(&Request { source: "".into(), query: Some(query.into()), at: Some(at.into()), ..Default::default() });
        assert!(response.diagnostics.iter().all(|d| d.fixes.is_empty()));
    }
    let valid = serde_json::to_value(respond(&Request { source: "x: 1 · 2 // ÷".into(), ..Default::default() })).unwrap();
    assert!(valid["diagnostics"].as_array().unwrap().iter().all(|d| d.get("fixes").is_none()));

    let mut source = "x: 2 × 3 ⋅ 4 ÷ 2".to_owned();
    let response = respond(&Request { source: source.clone(), ..Default::default() });
    let mut fixes: Vec<_> = response.diagnostics.into_iter().flat_map(|d| d.fixes).collect();
    fixes.sort_by_key(|fix| std::cmp::Reverse(fix.span.start));
    for fix in fixes {
        source.replace_range(fix.span.start..fix.span.end, &fix.replacement);
    }
    let response = respond(&Request { source, query: Some("x".into()), at: Some("0".into()), ..Default::default() });
    assert!(response.diagnostics.is_empty());
    assert_eq!(response.display.as_deref(), Some("12"));
}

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

#[test]
fn outline_exposes_block_keys_and_spans_even_when_their_entry_never_wins() {
    let source = "s() { [0_t]: { hidden: { nested: 1 } }, [0_t]: 2 }\nt() { [=>]: { g(0_t) } }\n";
    let model = Model::compile(source);
    assert!(model.diagnostics().is_empty());
    let outline = model.outline();
    let stream = &outline.streams[0];
    assert_eq!(stream.entries.len(), 2);
    assert_eq!(
        stream
            .block_keys
            .iter()
            .map(|key| key.key.as_str())
            .collect::<Vec<_>>(),
        ["hidden", "nested"]
    );
    let hidden = &stream.block_keys[0];
    assert_eq!(&source[hidden.span.start..hidden.span.end], "hidden");
    assert!(source[hidden.entry_span.start..hidden.entry_span.end].starts_with("hidden:"));
    let nested = &stream.block_keys[1];
    assert_eq!(&source[nested.span.start..nested.span.end], "nested");
    let shorthand = &outline.streams[1].block_keys[0];
    assert_eq!(shorthand.key, "g");
    assert_eq!(&source[shorthand.span.start..shorthand.span.end], "g");
    assert_eq!(
        &source[shorthand.entry_span.start..shorthand.entry_span.end],
        "g(0_t)"
    );

    let response = respond(&Request {
        source: source.into(),
        outline: true,
        semantic_tokens: true,
        ..Default::default()
    });
    let json = serde_json::to_value(response).unwrap();
    assert_eq!(
        json["outline"]["streams"][0]["entries"]
            .as_array()
            .unwrap()
            .len(),
        2
    );
    assert_eq!(
        json["outline"]["streams"][0]["block_keys"]
            .as_array()
            .unwrap()
            .len(),
        2
    );
    assert_eq!(json["outline"]["streams"][1]["block_keys"][0]["key"], "g");
    assert!(json["semantic_tokens"]
        .as_array()
        .unwrap()
        .iter()
        .any(|token| {
            token["kind"] == "blockKey"
                && token["span"]["start"]["character"] == 15
                && token["modifiers"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|modifier| modifier == "neverWins")
        }));
}

#[test]
fn execution_records_real_recursive_instances_without_changing_the_reading() {
    let source = "g: 9.8\n\
drop() {\n\
    [1ₜ ⇒] : bounce(1ₜ, 4.9),\n\
}\n\
bounce(xₜ, v) {\n\
    [xₜ ⇒ xₜ + (2·v/g)ₜ] : v·(observation - x) - g·(observation - x)²/2,\n\
    [xₜ + (2·v/g)ₜ ⇒] : bounce(xₜ + (2·v/g)ₜ, v/2),\n\
}\n\
observation: 2.25\n";
    let request = serde_json::json!({"source": source, "query": "drop", "at": "2.25", "execution": true});
    let with_trace = serde_json::to_value(respond(&serde_json::from_value(request.clone()).unwrap())).unwrap();
    let mut plain_request = request;
    plain_request.as_object_mut().unwrap().remove("execution");
    let plain = serde_json::to_value(respond(&serde_json::from_value(plain_request).unwrap())).unwrap();
    assert_eq!(with_trace["reading"], plain["reading"]);
    assert_eq!(with_trace["display"], "0.30625");
    assert!(plain.get("execution").is_none());
    assert_eq!(with_trace["execution"]["kind"], "complete");
    let calls = with_trace["execution"]["calls"].as_array().unwrap();
    let bounces: Vec<_> = calls.iter().enumerate()
        .filter(|(_, c)| c["stream"] == "bounce" && c["coverage"] == false)
        .collect();
    assert_eq!(bounces.len(), 2);
    let (outer_index, outer) = bounces[0];
    let (inner_index, inner) = bounces[1];
    assert_eq!(inner["parent"], outer_index);
    assert_eq!(calls[0]["direct_result"], outer_index);
    assert_eq!(outer["direct_result"], inner_index);
    assert!(inner["direct_result"].is_null());
    assert_eq!(outer["arguments"][0]["reading"]["value"]["key"], "1");
    assert_eq!(outer["arguments"][1]["reading"]["value"]["key"], "49/10");
    assert_eq!(inner["arguments"][0]["reading"]["value"]["key"], "2");
    assert_eq!(inner["arguments"][1]["reading"]["value"]["key"], "49/20");
    assert_eq!(inner["arguments"][1]["parameter"], "v");
    assert_eq!(inner["arguments"][1]["span"]["line"], 7);
    assert_eq!(inner["arguments"][0]["anchor"], true);
    assert_eq!(inner["scope"]["lo"]["key"], "2");
    assert_eq!(inner["scope"]["hi"]["key"], "5/2");
    assert_eq!(inner["scope"]["span"]["line"], 6);
    assert_eq!(inner["reading"]["value"]["key"], "49/160");
    assert_eq!(inner["reading"]["from"]["line"], 6);
    assert!(calls.iter().any(|c| c["stream"] == "g" && c["coverage"] == true));
}

#[test]
fn execution_reports_cached_calls_and_does_not_invent_conditional_history() {
    let run = |source, query, budget| {
        let request = serde_json::json!({
            "source": source, "query": query, "at": "1", "budget": budget, "execution": true
        });
        serde_json::to_value(respond(&serde_json::from_value(request).unwrap())).unwrap()
    };
    let cached = run("a: 2\nb: a + 1\nx: b + b\n", "x", 100);
    let calls = cached["execution"]["calls"].as_array().unwrap();
    let b: Vec<_> = calls.iter().enumerate().filter(|(_, c)| c["stream"] == "b").collect();
    assert_eq!(b.len(), 2);
    assert_eq!(b[0].1["cached"], false);
    assert_eq!(b[1].1["cached"], true);
    assert!(b[1].1["scope"].is_null());
    assert!(b[1].1["direct_result"].is_null());
    assert!(calls[0]["direct_result"].is_null());
    assert!(!calls.iter().any(|call| call["parent"] == b[1].0));
    let merged = run("x() { [⇒] : { a: 1 }, [⇒] : { b: 2 }, }\n", "x", 100);
    assert!(merged["execution"]["calls"][0]["scope"].is_null());
    let argument = run("g: 2\nid(v) { [⇒] : v, }\nx: id(g + 0)\n", "x", 100);
    let calls = argument["execution"]["calls"].as_array().unwrap();
    let direct = calls[0]["direct_result"].as_u64().unwrap() as usize;
    assert_eq!(calls[direct]["stream"], "id");
    assert!(calls.iter().any(|call| call["stream"] == "g" && call["parent"] == 0));
    let conditional = run("x() { [0ₜ ⇒ aₜ] : 1, }\n", "x", 100);
    assert_eq!(conditional["execution"]["kind"], "conditional");
    assert!(conditional["execution"].get("calls").is_none());
    let unfinished = run("a: 2\nx: a + a\n", "x", 0);
    assert_eq!(unfinished["execution"]["kind"], "unfinished");
    assert!(unfinished["execution"].get("calls").is_none());
}

#[test]
fn execution_keeps_stream_arguments_and_source_locations() {
    let request = serde_json::json!({
        "source": "α: 4\npass(f) { [⇒] : f(1), }\n",
        "query": "pass(α)",
        "at": "1",
        "execution": true
    });
    let result = serde_json::to_value(respond(&serde_json::from_value(request).unwrap())).unwrap();
    let calls = result["execution"]["calls"].as_array().unwrap();
    assert_eq!(calls[0]["stream"], "pass");
    assert_eq!(calls[0]["span"]["in"], "query");
    assert_eq!(calls[0]["arguments"][0]["kind"], "stream");
    assert_eq!(calls[0]["arguments"][0]["name"], "α");
    assert_eq!(calls[0]["arguments"][0]["span"]["in"], "query");
    assert_eq!(calls[0]["arguments"][0]["parameter_span"]["in"], "source");
    assert_eq!(calls[1]["stream"], "α");
    assert_eq!(calls[1]["parent"], 0);
    assert_eq!(calls[1]["span"]["in"], "source");
    assert_eq!(calls[1]["coordinate"]["value"]["key"], "1");
    assert_eq!(calls[1]["reading"]["value"]["key"], "4");
    let invalid = serde_json::json!({"source": "", "query": "(", "at": "1", "execution": true});
    let result = serde_json::to_value(respond(&serde_json::from_value(invalid).unwrap())).unwrap();
    assert!(result["execution"].is_null());
    let gap = serde_json::json!({
        "source": "missing() { [0ₜ ⇒ 1ₜ] : 1, }\nouter: missing(missing(2))\n",
        "query": "outer", "at": "0", "execution": true
    });
    let result = serde_json::to_value(respond(&serde_json::from_value(gap).unwrap())).unwrap();
    let calls = result["execution"]["calls"].as_array().unwrap();
    let unresolved = calls.iter().find(|call| call["coordinate"]["kind"] == "no_value").unwrap();
    assert_eq!(unresolved["coordinate"]["reading"]["kind"], "gap");
}

#[test]
fn execution_keeps_a_recursive_direct_result_chain() {
    let request = serde_json::json!({
        "source": "step(xₜ) {\n    [xₜ ⇒ xₜ + 1ₜ] : x,\n    [xₜ + 1ₜ ⇒] : step(xₜ + 1ₜ),\n}\n",
        "query": "step(0ₜ)", "at": "64.5", "budget": 200, "execution": true
    });
    let result = serde_json::to_value(respond(&serde_json::from_value(request).unwrap())).unwrap();
    assert_eq!(result["execution"]["kind"], "complete");
    let calls = result["execution"]["calls"].as_array().unwrap();
    assert_eq!(calls.len(), 65);
    for (index, call) in calls.iter().enumerate() {
        assert_eq!(call["arguments"][0]["reading"]["value"]["key"], index.to_string());
        if index + 1 == calls.len() {
            assert!(call["direct_result"].is_null());
        } else {
            assert_eq!(call["direct_result"], index + 1);
        }
    }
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
fn exact_rational_json_readings_have_correct_floats() {
    let response = |query: String| {
        let request = serde_json::json!({"source": "", "query": query, "at": "0"});
        let out = isn(&["json"], serde_json::to_vec(&request).unwrap().as_slice());
        assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
        let json = String::from_utf8(out.stdout).unwrap();
        let response: Value = serde_json::from_str(&json).unwrap();
        assert_eq!(response["diagnostics"], serde_json::json!([]));
        (response, json)
    };
    let float_token = |json: &str| {
        json.split("\"float\":")
            .nth(1)
            .unwrap()
            .split(|c: char| !(c.is_ascii_digit() || matches!(c, '.' | '-' | '+' | 'e' | 'E')))
            .next()
            .unwrap()
            .to_owned()
    };

    let numerator = format!("606{}1", "0".repeat(689));
    let denominator = format!("1{}1", "0".repeat(692));
    let (large, large_json) = response(format!("{numerator}/{denominator}"));
    let number = &large["reading"]["value"];
    assert_eq!(number["type"], "number");
    assert_eq!(number["exact"], true);
    assert!(number["float"].is_number());
    assert_eq!(
        float_token(&large_json).parse::<f64>().unwrap().to_bits(),
        0.606f64.to_bits()
    );

    let (mixed, mixed_json) = response("(10^400 + 1)/10^400 + sqrt(4)".into());
    let number = &mixed["reading"]["value"];
    assert_eq!(number["type"], "number");
    assert_eq!(number["exact"], false);
    assert!(number["float"].is_number());
    assert_eq!(float_token(&mixed_json).parse::<f64>().unwrap(), 3.0);
    assert!(number["key"].as_str().unwrap().starts_with('~'));
    assert_eq!(mixed["display"], "≈3");

    let (rounded, rounded_json) = response("709379468099541889/643593982513696238".into());
    let number = &rounded["reading"]["value"];
    assert_eq!(number["type"], "number");
    assert_eq!(number["exact"], true);
    assert_eq!(
        float_token(&rounded_json).parse::<f64>().unwrap().to_bits(),
        1.1022158183159299f64.to_bits()
    );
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
