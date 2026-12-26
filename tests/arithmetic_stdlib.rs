use isn::api::{Model, Reading, Value};

fn library() -> &'static str {
    include_str!("../stdlib/arithmetic.isn")
}

fn read(source: &str, query: &str) -> Reading {
    let model = Model::compile(source);
    model
        .query(query)
        .unwrap_or_else(|diagnostics| panic!("{diagnostics:#?}"))
        .read(&isn::api::Coordinate::integer(0), None)
}

fn number(source: &str, query: &str) -> Value {
    match read(source, query) {
        Reading::Value { value, .. } => value,
        other => panic!("{query} did not produce a value: {other:?}"),
    }
}

#[test]
fn arithmetic_helpers_keep_exact_rational_results() {
    for (query, expected) in [
        ("abs(-3)", "3"),
        ("abs(2/3)", "2/3"),
        ("abs(-7/4)", "7/4"),
        ("abs(0)", "0"),
        ("max(-3, -8)", "-3"),
        ("max(2, 5)", "5"),
        ("min(-3, -8)", "-8"),
        ("min(2, 5)", "2"),
        ("clamp(-7, -2, 5)", "-2"),
        ("clamp(7, -2, 5)", "5"),
        ("clamp(-1/2, -2/3, 0)", "-1/2"),
        ("outside(-7, -2, 5)", "5"),
        ("outside(7, -2, 5)", "2"),
        ("outside(-1/2, -2/3, 0)", "0"),
    ] {
        match number(library(), query) {
            Value::Number(number) => {
                assert_eq!(number.key, expected, "{query}");
                assert!(number.exact, "{query} should stay exact");
            }
            other => panic!("{query} returned {other:?}"),
        }
    }
}

#[test]
fn min_max_boundaries_and_zero_coordinate_are_exact() {
    for (query, expected) in [
        ("max(-2, -2)", "-2"),
        ("min(-2, -2)", "-2"),
        ("clamp(-2, -2, 5)", "-2"),
        ("clamp(5, -2, 5)", "5"),
        ("outside(-2, -2, 5)", "0"),
        ("outside(5, -2, 5)", "0"),
    ] {
        match number(library(), query) {
            Value::Number(number) => {
                assert_eq!(number.key, expected);
                assert!(number.exact);
            }
            other => panic!("{query} returned {other:?}"),
        }
    }

    for (query, expected) in [("zero(0_t)", "1"), ("zero(2_t)", "0")] {
        match number(library(), query) {
            Value::Number(number) => {
                assert_eq!(number.key, expected);
                assert!(number.exact);
            }
            other => panic!("{query} returned {other:?}"),
        }
    }
}

#[test]
fn approximate_abs_keeps_approximate_values() {
    match number(library(), "abs(-sqrt(2))") {
        Value::Number(number) => {
            assert!(!number.exact);
            assert_eq!(number.key, "~1.4142135623730951");
        }
        other => panic!("abs returned {other:?}"),
    }
}

#[test]
fn infinity_results_are_reported_only_where_formula_is_defined() {
    for (query, expected) in [("abs(inf)", "inf"), ("abs(-inf)", "inf"), ("max(inf, 2)", "inf"), ("min(-inf, 2)", "-inf")] {
        match number(library(), query) {
            Value::Number(number) => assert_eq!(number.key, expected, "{query}"),
            other => panic!("{query} returned {other:?}"),
        }
    }

    for query in ["max(-inf, 2)", "min(inf, 2)", "clamp(-inf, 0, 5)", "clamp(inf, 0, 5)", "outside(inf, 0, 5)", "outside(-inf, 0, 5)"] {
        assert!(matches!(read(library(), query), Reading::Error { .. }), "{query} should report an undefined arithmetic result");
    }
}

#[test]
fn symbolic_inputs_remain_symbolic_when_no_value_is_assumed() {
    let source = format!(
        "{}
abs_probe(r) {{ [⇒] : abs(r), }}
min_probe(r) {{ [⇒] : min(r, 2), }}
max_probe(r) {{ [⇒] : max(r, 2), }}
clamp_probe(r) {{ [⇒] : clamp(r, -1, 1), }}
outside_probe(r) {{ [⇒] : outside(r, -1, 1), }}",
        library()
    );
    for query in ["abs_probe(r)", "min_probe(r)", "max_probe(r)", "clamp_probe(r)", "outside_probe(r)"] {
        match read(&source, query) {
            Reading::Value { value: Value::Expression(expression), .. } => {
                assert!(expression.display.contains('r'), "{query}: {}", expression.display);
            }
            other => panic!("{query} should remain symbolic, got {other:?}"),
        }
    }
}
