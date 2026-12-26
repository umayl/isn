use isn::api::{respond, Reading, Request, Value};

const LIBRARY: &str = include_str!("../stdlib/solvers.isn");
const RATES: &str = "
    unit_rate(atₜ, y) { [⇒] : 1, }
    decay(atₜ, y) { [⇒] : -y, }
    rate_axis(aₜ, y) { [⇒] : t, }
    rate_anchor(aₜ, y) { [⇒] : a, }
";

fn read(extra: &str, query: &str, at: &str) -> Reading {
    let response = respond(&Request {
        source: format!("{LIBRARY}\n{RATES}\n{extra}"),
        query: Some(query.into()),
        at: Some(at.into()),
        budget: Some(100),
        ..Request::default()
    });
    assert!(
        response.diagnostics.is_empty(),
        "{:?}",
        response.diagnostics
    );
    response.reading.expect("a reading")
}

fn number(extra: &str, query: &str, at: &str, expected: &str) {
    match read(extra, query, at) {
        Reading::Value {
            value: Value::Number(number),
            ..
        } => {
            assert_eq!(number.key, expected, "{query} at {at}");
            assert!(number.exact, "{query} at {at} should be exact");
        }
        other => panic!("{query} at {at}: {other:?}"),
    }
}

#[test]
fn euler_reads_initial_and_forward_steps_exactly() {
    for (at, expected) in [("1/3", "3"), ("5/6", "7/2"), ("4/3", "4")] {
        let query = format!("euler(unit_rate, 3, 1/3ₜ, 1/2, {at})");
        number("", &query, at, expected);
    }
    number("", "euler(unit_rate, 3, 1/3ₜ, 1/2, 7/12)", "7/12", "13/4");
}

#[test]
fn midpoint_uses_the_midpoint_rate_and_keeps_exact_rationals() {
    for (at, expected) in [("0", "1"), ("1/4", "25/32"), ("1/2", "625/1024")] {
        let query = format!("midpoint(decay, 1, 0ₜ, 1/4, {at})");
        number("", &query, at, expected);
    }
    number("", "midpoint(decay, 1, 0ₜ, 1/4, 1/8)", "1/8", "57/64");
}

#[test]
fn time_dependent_rates_use_the_explicit_anchor_input() {
    number("", "euler(rate_anchor, 0, 0ₜ, 1, 1)", "1", "0");
    number("", "midpoint(rate_anchor, 0, 0ₜ, 1, 1)", "1", "1/2");
}

#[test]
fn rate_body_t_remains_free_without_an_implicit_coordinate() {
    // Bare `t` remains a free name; it is not an implicit solver coordinate.
    match read("", "euler(rate_axis, 0, 0ₜ, 1, 1)", "1") {
        Reading::Value {
            value: Value::Expression(expression),
            ..
        } => assert_eq!(expression.key, "t"),
        other => panic!("Euler rate body must preserve free t: {other:?}"),
    }
}

#[test]
fn negative_step_is_not_silently_treated_as_forward_integration() {
    for solver in ["euler", "midpoint"] {
        let query = format!("{solver}(unit_rate, 0, 1ₜ, -1/2, 1)");
        assert!(
            matches!(read("", &query, "1"), Reading::Unfinished { .. }),
            "{solver} must not silently treat a negative step as forward integration"
        );
    }
}

#[test]
fn zero_step_returns_initial_value_then_errors_elsewhere() {
    for solver in ["euler", "midpoint"] {
        let query = format!("{solver}(unit_rate, 2, 0ₜ, 0, 0)");
        number("", &query, "0", "2");
        let later = read(
            "",
            &format!("{solver}(unit_rate, 2, 0ₜ, 0, 1)"),
            "1",
        );
        assert!(
            matches!(later, Reading::Error { .. }),
            "{solver}: {later:?}"
        );
    }
}

#[test]
fn rate_law_can_remain_a_symbolic_callable() {
    let euler_query = "euler(method, 1, 0ₜ, 1/2, 1/2)";
    match read("", euler_query, "1/2") {
        Reading::Value {
            value: Value::Expression(expression),
            ..
        } => assert!(
            expression.display.contains("method(0, 1)"),
            "{}",
            expression.display
        ),
        other => panic!("symbolic Euler rate was not preserved: {other:?}"),
    }

    let midpoint_query = "midpoint(method, 1, 0ₜ, 1/2, 1/2)";
    match read("", midpoint_query, "1/2") {
        Reading::Value {
            value: Value::Expression(expression),
            ..
        } => {
            assert!(
                expression.display.contains("method("),
                "{}",
                expression.display
            );
            assert!(
                expression.display.contains("0.25"),
                "{}",
                expression.display
            );
        }
        other => panic!("symbolic midpoint rate was not preserved: {other:?}"),
    }
}

#[test]
fn omitted_step_width_is_not_supplied_by_the_library() {
    for solver in ["euler", "midpoint"] {
        let query = format!("{solver}(unit_rate, 1, 0ₜ)");
        assert!(
            matches!(read("", &query, "0"), Reading::Error { .. }),
            "{solver}: {:?}",
            read("", &query, "0")
        );
    }
}

#[test]
fn omitted_position_is_not_supplied_by_the_library() {
    for solver in ["euler", "midpoint"] {
        let query = format!("{solver}(unit_rate, 1, 0ₜ, 1)");
        assert!(
            matches!(read("", &query, "0"), Reading::Error { .. }),
            "{solver}: {:?}",
            read("", &query, "0")
        );
    }
}
