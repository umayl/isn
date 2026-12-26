use isn::api::{Coordinate, Model, Reading, Value};

fn snap(query: &str) -> Reading {
    let model = Model::compile(include_str!("../stdlib/snap.isn"));
    model
        .query(query)
        .unwrap_or_else(|diagnostics| panic!("{diagnostics:#?}"))
        .read(&Coordinate::integer(0), None)
}

#[test]
fn snap_floors_positive_and_negative_values_on_a_rational_grid() {
    for (query, expected) in [("snap(17/6, 2/3)", "8/3"), ("snap(-17/6, 2/3)", "-10/3")] {
        let Reading::Value {
            value: Value::Number(number),
            ..
        } = snap(query)
        else {
            panic!("{query} did not produce a number");
        };
        assert_eq!(number.key, expected);
        assert!(number.exact);
    }
}

#[test]
fn snap_keeps_rational_results_exact() {
    let Reading::Value {
        value: Value::Number(number),
        ..
    } = snap("snap(1/3, 1/10)")
    else {
        panic!("snap did not produce a number");
    };
    assert_eq!(number.key, "3/10");
    assert!(number.exact);
}

#[test]
fn snap_with_a_negative_grid_follows_the_formula_and_stays_exact() {
    let Reading::Value {
        value: Value::Number(number),
        ..
    } = snap("snap(17/6, -2/3)")
    else {
        panic!("snap did not produce a number");
    };
    assert_eq!(number.key, "10/3");
    assert!(number.exact);
}

#[test]
fn snap_rejects_a_zero_grid() {
    assert!(matches!(snap("snap(1, 0)"), Reading::Error { .. }));
}
