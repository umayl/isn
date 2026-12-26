#[path = "../examples/support/rational_vs_float.rs"]
mod fixture;

#[test]
fn equivalent_explicit_anchors_preserve_exactness() {
    let cases = fixture::setup();
    for case in &cases {
        let exact_coordinate = case.exact_coordinate.number();
        let approximate_coordinate = case.approximate_coordinate.number();
        assert!(exact_coordinate.exact, "{}", exact_coordinate.key);
        assert!(!approximate_coordinate.exact, "{}", case.seed);
        assert_eq!(
            exact_coordinate.float, approximate_coordinate.float,
            "{}",
            case.seed
        );

        let rational = fixture::number(case.exact_query.read(&case.exact_coordinate, None));
        let float = fixture::number(
            case.approximate_query
                .read(&case.approximate_coordinate, None),
        );
        assert!(rational.exact, "{}", exact_coordinate.key);
        assert_eq!(rational.key, case.expected, "{}", exact_coordinate.key);
        assert!(!float.exact, "{}", case.seed);

        // Independent f64 evaluation of the explicit anchor expression in source order.
        let t = approximate_coordinate.float;
        let expected_float = (t + 1.0 / 3.0) * (t - 2.0 / 5.0) / (t + 7.0 / 3.0) + 1.0 / 7.0;
        assert_eq!(
            float.float.to_bits(),
            expected_float.to_bits(),
            "{}",
            case.seed
        );
    }
}

#[test]
fn division_by_zero_is_an_error_for_both_coordinate_representations() {
    use isn::api::{Coordinate, Reading};

    let model = isn::api::Model::compile(fixture::SOURCE);
    assert!(model.diagnostics().is_empty(), "{:?}", model.diagnostics());
    let exact_query = model.query("sample((-7/3)_t)").unwrap();
    let approximate_query = model.query("sample((-sqrt(49)/3)_t)").unwrap();
    let exact = Coordinate::ratio(0, 1).unwrap();
    let approximate = Coordinate::approx(0.0).unwrap();
    // The explicit anchors in both calls make the denominator zero, exactly and in f64.
    assert!(matches!(
        exact_query.read(&exact, None),
        Reading::Error { .. }
    ));
    assert!(matches!(
        approximate_query.read(&approximate, None),
        Reading::Error { .. }
    ));
}
