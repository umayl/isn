use isn::api::{Reading, Request, Severity, Value, respond};

const DOC: &str = include_str!("../docs/patterns.md");

fn source() -> String {
    let doc = DOC.replace('\r', "");
    doc.split_once("```isn\n")
        .and_then(|(_, rest)| rest.split_once("\n```"))
        .expect("patterns document has an ISN example")
        .0
        .to_string()
}

fn read(query: &str, at: &str) -> (Reading, String) {
    let response = respond(&Request {
        source: source(),
        query: Some(query.into()),
        at: Some(at.into()),
        ..Request::default()
    });
    assert!(
        response.diagnostics.iter().all(|d| d.severity != Severity::Error),
        "{:?}",
        response.diagnostics
    );
    (response.reading.expect("reading"), response.display.expect("display"))
}

#[test]
fn input_and_coordinate_are_independent() {
    for (query, at, expected) in [
        ("position(1)", "1", "1"),
        ("position(1)", "2", "1"),
        ("between(12, 20, 1/4)", "0", "14"),
    ] {
        assert_eq!(read(query, at).1, expected, "{query} at {at}");
    }
    assert!(matches!(read("position(1)", "3").0, Reading::Gap { .. }));
}

#[test]
fn named_coordinates_look_up_points_and_free_names_stay_symbolic() {
    assert_eq!(read("measurements(first)", "0").1, "12");
    assert_eq!(read("measurements(second)", "0").1, "20");
    assert!(matches!(read("measurements(2_t)", "0").0, Reading::Gap { .. }));
    assert_eq!(read("running(measurements, 0_t)", "0").1, "12");
    assert_eq!(read("running(measurements, 0_t)", "1").1, "32");
    assert_eq!(read("anchored(0_t, 7)", "0").1, "7");
    assert_eq!(read("anchored(-1_t, 7)", "0").1, "17");
    assert_eq!(read("sample(7)", "0").1, "7");
    assert_eq!(read("next_sample(0)", "0").1, "17");
    let (reading, display) = read("open_value", "0");
    assert!(matches!(reading, Reading::Value { value: Value::Expression(_), .. }));
    assert_eq!(display, "unknown + 1");
    let (reading, display) = read("marked", "2");
    let Reading::Cases { cases } = reading else { panic!("expected conditional reading") };
    assert_eq!(cases.len(), 3);
    assert_eq!(display, "3 when marker = 2; no value otherwise");
    assert_eq!(read("marked", "0").1, "3 when marker = 0; no value otherwise");
    let (reading, display) = read("marked_or_four", "2");
    assert!(matches!(reading, Reading::Cases { .. }));
    assert!(!display.contains("no value"), "{display}");
    let bound = respond(&Request {
        source: format!("{}\nmarker: 2\n", source()),
        query: Some("marked".into()),
        at: Some("2".into()),
        ..Request::default()
    });
    assert_eq!(bound.display.as_deref(), Some("3"));
}
