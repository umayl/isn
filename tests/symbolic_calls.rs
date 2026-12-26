use isn::api::{Reading, Request, Value, respond};

fn read(source: &str, query: &str, at: &str) -> Reading {
    let response = respond(&Request {
        source: source.into(),
        query: Some(query.into()),
        at: Some(at.into()),
        ..Request::default()
    });
    assert!(response.diagnostics.is_empty(), "{:?}", response.diagnostics);
    response.reading.expect("a reading")
}

fn expression(source: &str, query: &str) -> String {
    match read(source, query, "0") {
        Reading::Value { value: Value::Expression(value), .. } => value.display,
        other => panic!("expected expression, got {other:?}"),
    }
}

#[test]
fn roadmap_free_method_matches_direct_call() {
    let direct = "root() { [⇒] : method(sq, dsq, 1, 0ₜ) }";
    let input = "root(method) { [⇒] : method(sq, dsq, 1, 0ₜ) }";
    assert_eq!(expression(direct, "root"), "method(sq, dsq, 1, 0)");
    assert_eq!(expression(input, "root(method)"), expression(direct, "root"));
}

#[test]
fn free_callable_survives_nested_inputs_and_keeps_its_name() {
    let source = "
        outer(method) { [=>] : inner(method) }
        inner(f) { [=>] : f(2, nested(3)) }
    ";
    assert_eq!(expression(source, "outer(method)"), "method(2, nested(3))");
    assert_eq!(expression(source, "outer(other)"), "other(2, nested(3))");
}

#[test]
fn symbolic_call_uses_arguments_and_native_semantics() {
    let source = "
        invoke(f, x) { [=>] : f(x + 1) }
        apply(f) { [=>] : invoke(f, 2) }
    ";
    assert_eq!(expression(source, "apply(method)"), "method(3)");
    match read(source, "invoke(sin, -1)", "0") {
        Reading::Value { value: Value::Number(n), .. } => assert_eq!(n.key, "0"),
        other => panic!("expected native result, got {other:?}"),
    }
}

#[test]
fn callable_name_and_computed_symbol_have_distinct_memo_keys() {
    let source = "
        invoke(f) { [=>] : f(1) }
        both() { [=>] : invoke(method) + invoke(method + 0) }
    ";
    match read(source, "both", "0") {
        Reading::Error { message, .. } => assert_eq!(message, "`f` is a number and cannot be called"),
        other => panic!("expected number-call error, got {other:?}"),
    }
}

#[test]
fn bound_stream_still_calls_the_stream() {
    let source = "
        method(x) { [=>] : x * 2 }
        root(f) { [=>] : f(3) }
    ";
    match read(source, "root(method)", "0") {
        Reading::Value { value: Value::Number(n), .. } => assert_eq!(n.key, "6"),
        other => panic!("expected stream result, got {other:?}"),
    }
}

#[test]
fn known_numbers_still_cannot_be_called() {
    let source = "
        xs() { [0ₜ] : 3, [1ₜ] : 1, [2ₜ] : 4, [3ₜ] : 1, [4ₜ] : 5 }
        running(f, aₜ) {
            [aₜ ⇒ aₜ + 1ₜ] : f(aₜ),
            [aₜ + 1ₜ ⇒] : f(aₜ) + running(f, aₜ + 1ₜ),
        }
        sum() { [⇒] : running(xs(t), 0ₜ) }
        outer(f) { [=>] : inner(f) }
        inner(f) { [=>] : f(1) }
    ";
    for (query, expected) in [("sum", "`f` is a number and cannot be called"), ("outer(3)", "`f` is a number and cannot be called")] {
        match read(source, query, "0") {
            Reading::Error { message, .. } => assert_eq!(message, expected),
            other => panic!("expected number-call error, got {other:?}"),
        }
    }
}
