use isn::api::{respond, Reading, Request, Value};

fn read(source: &str, query: &str, at: &str) -> Reading {
    let response = respond(&Request {
        source: source.into(),
        query: Some(query.into()),
        at: Some(at.into()),
        ..Request::default()
    });
    assert!(
        response.diagnostics.is_empty(),
        "{:?}",
        response.diagnostics
    );
    response.reading.expect("a reading")
}

#[test]
fn bare_t_is_free_at_every_read_coordinate() {
    for at in ["0", "17/3"] {
        match read("", "t", at) {
            Reading::Value {
                value: Value::Expression(expression),
                ..
            } => {
                assert_eq!(expression.key, "t");
                assert_eq!(expression.names, ["t"]);
            }
            other => panic!("expected symbolic t at {at}, got {other:?}"),
        }
    }
}

#[test]
fn bare_t_can_be_explicitly_bound() {
    for at in ["0", "17/3"] {
        match read("t: 23\n", "t", at) {
            Reading::Value {
                value: Value::Number(number),
                ..
            } => assert_eq!(number.key, "23"),
            other => panic!("expected the explicit binding at {at}, got {other:?}"),
        }
    }
}

#[test]
fn bare_t_is_a_free_name_in_semantic_tokens() {
    let response = respond(&Request {
        source: "s() { [⇒] : t, }\n".into(),
        semantic_tokens: true,
        ..Request::default()
    });
    assert!(
        response.diagnostics.iter().any(|d| d.code == "likely-typo"),
        "{:?}",
        response.diagnostics
    );
    assert!(
        response
            .semantic_tokens
            .unwrap()
            .iter()
            .any(|token| token.kind == "freeName"),
        "bare t should use ordinary free-name highlighting"
    );
}

#[test]
fn tags_and_tagged_input_start_anchors_keep_their_meaning() {
    let source = "
        at_start(aₜ) {
            [aₜ ⇒ aₜ + 1ₜ] : a,
        }
    ";
    match read(source, "at_start(4ₜ)", "5") {
        Reading::Value {
            value: Value::Number(number),
            ..
        } => assert_eq!(number.key, "4"),
        other => panic!("expected the tagged input's start anchor to remain 4, got {other:?}"),
    }
    match read("point() { [4ₜ] : 8, }\n", "point", "4") {
        Reading::Value {
            value: Value::Number(number),
            ..
        } => assert_eq!(number.key, "8"),
        other => panic!("expected the tagged point to remain at 4, got {other:?}"),
    }
}

#[test]
fn progress_is_an_ordinary_name() {
    match read("s() { [2ₜ ⇒ 6ₜ] : progress, }\nprogress: 7\n", "s", "4") {
        Reading::Value {
            value: Value::Number(number),
            ..
        } => assert_eq!(number.key, "7"),
        other => panic!("expected the bound progress, got {other:?}"),
    }
}
