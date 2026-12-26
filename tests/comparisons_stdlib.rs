use isn::api::{Reading, Request, Value, respond};

const LIBRARY: &str = include_str!("../stdlib/comparisons.isn");

fn read(extra: &str, query: &str, at: &str) -> (Reading, String) {
    let response = respond(&Request {
        source: format!("{LIBRARY}\n{extra}"),
        query: Some(query.into()),
        at: Some(at.into()),
        ..Request::default()
    });
    assert!(
        response.diagnostics.is_empty(),
        "{:?}",
        response.diagnostics
    );
    (
        response.reading.expect("a reading"),
        response.display.expect("a display"),
    )
}

fn exact(query: &str, at: &str, expected: &str) {
    match read("", query, at).0 {
        Reading::Value {
            value: Value::Number(number),
            ..
        } => {
            assert_eq!(number.key, expected, "{query} at {at}");
            assert!(number.exact, "{query} at {at}");
        }
        other => panic!("{query} at {at}: {other:?}"),
    }
}

#[test]
fn finite_rational_bounds_are_closed_or_open_at_the_point() {
    for (at, below, under, above, over) in [
        ("1499/1000", "1", "1", "0", "0"),
        ("3/2", "1", "0", "1", "0"),
        ("1501/1000", "0", "0", "1", "1"),
        ("-7/3", "1", "1", "0", "0"),
    ] {
        for (stream, expected) in [
            ("below", below),
            ("under", under),
            ("above", above),
            ("over", over),
        ] {
            exact(&format!("{stream}(3/2)"), at, expected);
        }
    }
    exact("under(-7/3)", "-7/3", "0");
    exact("below(-7/3)", "-7/3", "1");
}

#[test]
fn infinite_coordinates_and_bounds_use_extended_order() {
    for (bound, at, below, under, above, over) in [
        ("0", "-inf", "1", "1", "0", "0"),
        ("0", "inf", "0", "0", "1", "1"),
        ("-inf", "-inf", "1", "0", "1", "0"),
        ("-inf", "0", "0", "0", "1", "1"),
        ("-inf", "inf", "0", "0", "1", "1"),
        ("inf", "-inf", "1", "1", "0", "0"),
        ("inf", "0", "1", "1", "0", "0"),
        ("inf", "inf", "1", "0", "1", "0"),
    ] {
        for (stream, expected) in [
            ("below", below),
            ("under", under),
            ("above", above),
            ("over", over),
        ] {
            exact(&format!("{stream}({bound})"), at, expected);
        }
    }
}

#[test]
fn comparison_accepts_a_callers_bound_at_the_current_coordinate() {
    let source = "check(bound) { [⇒] : under(bound), }";
    for (query, at, expected) in [
        ("check(3/2)", "4/3", "1"),
        ("check(3/2)", "3/2", "0"),
        ("check(3/2)", "5/3", "0"),
        ("check(2)", "3/2", "1"),
    ] {
        match read(source, query, at).0 {
            Reading::Value {
                value: Value::Number(number),
                ..
            } => {
                assert_eq!(number.key, expected, "{query}");
                assert!(number.exact);
            }
            other => panic!("{query}: {other:?}"),
        }
    }
}

#[test]
fn free_bound_produces_conditional_readings() {
    for (query, expected) in [
        ("below(bound)", "0 if bound < 2; 1 if bound >= 2"),
        ("under(bound)", "0 if bound <= 2; 1 if bound > 2"),
        ("above(bound)", "1 if bound <= 2; 0 if bound > 2"),
        ("over(bound)", "1 if bound < 2; 0 if bound >= 2"),
    ] {
        let (reading, display) = read("", query, "2");
        assert!(
            matches!(reading, Reading::Cases { .. }),
            "{query}: {reading:?}"
        );
        assert_eq!(display, expected, "{query}");
    }
}
