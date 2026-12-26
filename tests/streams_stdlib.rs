use isn::api::{Reading, Request, Value, respond};

const LIBRARY: &str = include_str!("../stdlib/streams.isn");
const SAMPLES: &str = "
xs() {
    [0ₜ] : 3,
    [1ₜ] : 1,
    [2ₜ] : 4,
    [3ₜ] : 1,
    [4ₜ] : 5,
}
";

fn read(extra: &str, query: &str, at: &str) -> (Reading, String) {
    let response = respond(&Request {
        source: format!("{LIBRARY}\n{extra}"),
        query: Some(query.into()),
        at: Some(at.into()),
        budget: Some(100_000),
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

fn assert_number(extra: &str, query: &str, at: &str, expected: &str) {
    match read(extra, query, at).0 {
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
fn pulse_is_a_point_including_fractional_and_infinite_anchors() {
    for (at, expected) in [("-2", "0"), ("1/2", "0"), ("3/2", "1"), ("1501/1000", "0")] {
        assert_number("", "pulse(3/2_t)", at, expected);
    }
    for at in ["-1000000", "0", "1000000"] {
        assert_number("", "pulse(inf_t)", at, "0");
    }
}

#[test]
fn pulse_preserves_free_and_undefined_anchors() {
    let (reading, display) = read("", "pulse(a_t)", "2");
    assert!(matches!(reading, Reading::Cases { .. }), "{reading:?}");
    assert_eq!(display, "0 if a < 2; 1 if a = 2; 0 if a > 2");
    assert!(matches!(
        read("", "pulse(undefined_t)", "2").0,
        Reading::Unknown { .. }
    ));
}

#[test]
fn running_samples_at_anchors_and_changes_at_each_integer_step() {
    for (at, expected) in [
        ("0", "3"),
        ("999/1000", "3"),
        ("1", "4"),
        ("2", "8"),
        ("5/2", "8"),
        ("3", "9"),
        ("4", "14"),
    ] {
        assert_number(SAMPLES, "running(xs, 0_t)", at, expected);
    }
    assert!(matches!(
        read(SAMPLES, "running(xs, 0_t)", "-1/1000").0,
        Reading::Gap { .. }
    ));
    assert!(matches!(
        read(SAMPLES, "running(xs, 0_t)", "5").0,
        Reading::Error { .. }
    ));
}

#[test]
fn running_uses_the_caller_anchor_and_its_supplied_stream() {
    let input = "
        fractional() {
            [1/2ₜ] : 2/3,
            [3/2ₜ] : -1/6,
            [5/2ₜ] : 5/4,
        }
    ";
    for (at, expected) in [
        ("1/2", "2/3"),
        ("1499/1000", "2/3"),
        ("3/2", "1/2"),
        ("5/2", "7/4"),
    ] {
        assert_number(input, "running(fractional, 1/2_t)", at, expected);
    }
    assert!(matches!(
        read(input, "running(fractional, 1/2_t)", "0").0,
        Reading::Gap { .. }
    ));
    assert!(matches!(
        read(input, "running(fractional, 1/2_t)", "7/2").0,
        Reading::Error { .. }
    ));
}

#[test]
fn running_keeps_free_stream_calls_and_rejects_non_streams() {
    for (at, expected) in [("0", "method(0)"), ("1", "method(0) + method(1)")] {
        let (reading, display) = read("", "running(method, 0_t)", at);
        assert!(
            matches!(
                reading,
                Reading::Value {
                    value: Value::Expression(_),
                    ..
                }
            ),
            "{reading:?}"
        );
        assert_eq!(display, expected);
    }
    assert!(matches!(
        read(SAMPLES, "running(xs(t), 0_t)", "0").0,
        Reading::Error { .. }
    ));
}

#[test]
fn running_does_not_replace_undefined_samples_or_endpoints() {
    let input = "bad() { [0ₜ] : 2, [1ₜ] : undefined, }";
    assert_number(input, "running(bad, 0_t)", "0", "2");
    assert!(matches!(
        read(input, "running(bad, 0_t)", "1").0,
        Reading::Error { .. }
    ));
    let result = read(input, "running(bad, undefined_t)", "0").0;
    match result {
        Reading::Error { notes, .. } => {
            assert!(
                notes.iter().any(|note| note.contains("undefined")),
                "{notes:?}"
            );
        }
        other => panic!("undefined anchor must not acquire a default: {other:?}"),
    }
}
