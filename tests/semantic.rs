use isn::api::{Request, SemanticToken, respond};

fn tokens(source: &str) -> Vec<SemanticToken> {
    let req = Request {
        source: source.into(),
        semantic_tokens: true,
        ..Request::default()
    };
    respond(&req).semantic_tokens.unwrap()
}

fn text<'a>(source: &'a str, token: &SemanticToken) -> &'a str {
    let start = &token.span.start;
    let end = &token.span.end;
    assert_eq!(start.line, end.line);
    let line = source.split('\n').nth(start.line).unwrap();
    let byte = |pos| {
        line.char_indices()
            .map(|(i, _)| i)
            .chain(std::iter::once(line.len()))
            .find(|&i| line[..i].encode_utf16().count() == pos)
            .unwrap()
    };
    &line[byte(start.character)..byte(end.character)]
}

#[test]
fn semantic_resolution_and_shadowing_at_uses() {
    let source = "sqrt(x_t) { [=>]: x }\nflow(aₜ, sqrt, cos) {\n [aₜ =>]: { k: sqrt + a + wind + undefined, n: cos(1), other: sqrt(2), native: sin(1), weird: exp(1,2), foo(1) }\n}\nuse() { [=>]: sqrt(1) }\n";
    let ts = tokens(source);
    let hits: Vec<_> = ts
        .iter()
        .map(|t| (text(source, t), t.kind, t.modifiers.as_slice()))
        .collect();
    assert!(hits.contains(&("a", "anchor", &[][..])));
    assert!(hits.contains(&("wind", "freeName", &[][..])));
    assert!(hits.contains(&("undefined", "undefined", &[][..])));
    assert!(hits.contains(&("k", "blockKey", &["declaration"][..])));
    assert!(hits.contains(&("sin", "native", &[][..])));
    assert!(hits.contains(&("exp", "freeName", &[][..])));
    assert!(hits.contains(&("foo", "freeName", &["blockKey"][..])));
    assert!(hits.contains(&("sqrt", "valueInput", &["shadowedNative"][..])));
    assert!(hits.contains(&("cos", "valueInput", &["shadowedNative"][..])));
    assert!(hits.contains(&("sqrt", "stream", &["shadowedNative"][..])));
    assert!(hits.contains(&("sqrt", "valueInput", &["declaration"][..])));
}

#[test]
fn positions_are_utf16_and_recovered_source_remains_useful() {
    let source = "😀 été(aₜ) { [aₜ =>]: { clé: a } }\r\nbad ?\r\nok(v) { [=>]: v + other }\r\n";
    let ts = tokens(source);
    let first = &ts[0];
    assert_eq!(text(source, first), "été");
    assert_eq!(
        (
            first.span.start.line,
            first.span.start.character,
            first.span.end.character
        ),
        (0, 3, 6)
    );
    assert!(
        ts.iter()
            .any(|t| text(source, t) == "clé" && t.kind == "blockKey")
    );
    assert!(
        ts.iter()
            .any(|t| text(source, t) == "ok" && t.span.start.line == 2)
    );
    assert!(
        ts.iter()
            .any(|t| text(source, t) == "other" && t.kind == "freeName")
    );
    for pair in ts.windows(2) {
        let a = &pair[0].span.end;
        let b = &pair[1].span.start;
        assert!((a.line, a.character) <= (b.line, b.character));
    }
}

#[test]
fn never_wins_is_not_guessed_for_overlaps_or_keyed_values() {
    let source =
        "s() { [0_t => 10_t]: { a: 1, b: 2 }, [0_t => 10_t]: { a: 3 }, [5_t]: { a: 4 } }\n";
    let ts = tokens(source);
    assert!(!ts.is_empty());
    assert!(ts.iter().all(|t| !t.modifiers.contains(&"neverWins")));
}

#[test]
fn proven_entries_dim_semantic_and_lexical_tokens_without_overlap() {
    let source = "s() { [0_t => 10_t]: { key: free }, [0_t => 10_t]: undefined }\n";
    let ts = tokens(source);
    assert!(ts.iter().any(|t| text(source, t) == "key"
        && t.kind == "blockKey"
        && t.modifiers.contains(&"neverWins")));
    assert!(ts.iter().any(|t| text(source, t) == "0"
        && t.kind == "number"
        && t.modifiers.contains(&"neverWins")));
    assert!(ts.iter().any(|t| text(source, t) == "["
        && t.kind == "operator"
        && t.modifiers.contains(&"neverWins")));
    assert!(
        ts.iter()
            .any(|t| text(source, t) == "undefined" && !t.modifiers.contains(&"neverWins"))
    );
    for pair in ts.windows(2) {
        let a = &pair[0].span.end;
        let b = &pair[1].span.start;
        assert!((a.line, a.character) <= (b.line, b.character));
    }
}

#[test]
fn large_streams_still_receive_proven_never_wins_tokens() {
    let source = format!("s() {{ {} }}", vec!["[=>]: free"; 1500].join(", "));
    let ts = tokens(&source);
    assert_eq!(
        ts.iter()
            .filter(|t| t.kind == "freeName" && t.modifiers.contains(&"neverWins"))
            .count(),
        1499
    );
}

#[test]
fn semantic_positions_recognize_standalone_cr_and_crlf() {
    let source = "s() { [=>]: 1,\ry: x,\r\nz: q }";
    let ts = tokens(source);
    assert!(
        ts.iter()
            .any(|t| t.kind == "blockKey" && t.span.start.line == 1 && t.span.start.character == 0)
    );
    assert!(
        ts.iter()
            .any(|t| t.kind == "blockKey" && t.span.start.line == 2 && t.span.start.character == 0)
    );
}

#[test]
fn api_and_diagnostic_positions_agree_on_standalone_cr() {
    let source = "s() { [=>]: 1 }\rs() { [=>]: 2 }\r\n";
    let model = isn::api::Model::compile(source);
    let label = &model.diagnostics()[0].labels[0];
    assert_eq!((label.span.line, label.span.col), (2, 1));
    let indexed = isn::diag::Source::new("source", source);
    assert_eq!(indexed.line(label.span.start), 2);
    assert_eq!(indexed.line_text(2), "s() { [=>]: 2 }");
    assert_eq!(isn::read::line_of(source, label.span.start), 2);
    let unchanged = isn::api::Model::compile("x: 1 // comment\ry: 2\nz: 3\n");
    let names: Vec<_> = unchanged
        .outline()
        .streams
        .into_iter()
        .map(|s| s.name)
        .collect();
    assert_eq!(names, ["x", "z"]);
}

#[test]
fn omitted_duplicate_bodies_and_invalid_callees_have_no_invented_resolution() {
    let source = "s(v) { [=>]: v }\ns(other) { [=>]: other }\nx() { [=>]: (missing)(1) }\n";
    let ts = tokens(source);
    assert!(
        !ts.iter()
            .any(|t| text(source, t) == "other" || text(source, t) == "missing")
    );
    assert!(
        ts.iter()
            .any(|t| text(source, t) == "v" && t.kind == "valueInput")
    );
}

#[test]
fn opt_in_preserves_existing_json_shape() {
    let old: Request = serde_json::from_str(r#"{"source":""}"#).unwrap();
    assert!(
        serde_json::to_value(respond(&old))
            .unwrap()
            .get("semantic_tokens")
            .is_none()
    );
    let explicit_false: Request =
        serde_json::from_str(r#"{"source":"","semantic_tokens":false}"#).unwrap();
    assert!(
        serde_json::to_value(respond(&explicit_false))
            .unwrap()
            .get("semantic_tokens")
            .is_none()
    );
    let new: Request = serde_json::from_str(r#"{"source":"","semantic_tokens":true}"#).unwrap();
    assert_eq!(
        serde_json::to_value(respond(&new)).unwrap()["semantic_tokens"],
        serde_json::json!([])
    );
}
