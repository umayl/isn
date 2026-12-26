use isn::api::{Number, Reading, Request, Value, respond};

const LIBRARY: &str = include_str!("../stdlib/root_solvers.isn");
const FUNCTIONS: &str = "
    feedback() { [⇒] : 1 + feedback(0ₜ)/2, }
    residual(aₜ) { [⇒] : a - (1 + a/2), }
    residual_prime() { [⇒] : 1/2, }
    square_minus_two(aₜ) { [⇒] : a*a - 2, }
    square_prime(aₜ) { [⇒] : 2*a, }
    reverse_square(aₜ) { [⇒] : 2 - a*a, }
    linear(aₜ) { [⇒] : a - 3/2, }
    reverse_linear(aₜ) { [⇒] : 3/2 - a, }
    tiny_positive() { [⇒] : sqrt(1/10^300)*sqrt(1/10^100), }
    tiny(aₜ) { [⇒] : sqrt(1/10^200)*sqrt(1/10^200)*(a - 7/4), }
    tiny_reverse(aₜ) { [⇒] : -sqrt(1/10^200)*sqrt(1/10^200)*(a - 7/4), }
    tiny_left(aₜ) { [⇒] : sqrt(1/10^200)*sqrt(1/10^200)*(a - 5/4), }
    tiny_left_reverse(aₜ) { [⇒] : -sqrt(1/10^200)*sqrt(1/10^200)*(a - 5/4), }
    huge(aₜ) { [⇒] : sqrt(10^200)*sqrt(10^200)*(a - 7/4), }
    huge_reverse(aₜ) { [⇒] : -sqrt(10^200)*sqrt(10^200)*(a - 7/4), }
    zero_law() { [⇒] : 0, }
    no_residual() { [10ₜ] : 1, }
    use_newton(steps) { [⇒] : newton(square_minus_two, square_prime, 1, steps), }
    use_bisect(steps) { [⇒] : bisect(square_minus_two, 1, 2, steps), }
";

fn read(source: &str, query: &str, at: &str) -> Reading {
    let response = respond(&Request {
        source: source.into(),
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
    response.reading.expect("a reading")
}

#[test]
fn bisection_compares_signs_without_multiplying_residuals() {
    for function in ["tiny", "tiny_reverse", "huge", "huge_reverse"] {
        exact(&format!("bisect({function}, 1, 2, 1)"), "0", "7/4");
        exact(&format!("bisect({function}, 1, 2, 2)"), "0", "13/8");
    }
    for function in [
        "tiny_left",
        "tiny_left_reverse",
        "linear",
        "reverse_linear",
        "zero_law",
    ] {
        exact(&format!("bisect({function}, 1, 2, 1)"), "0", "5/4");
    }
}

fn solve(query: &str, at: &str) -> Reading {
    read(&format!("{LIBRARY}\n{FUNCTIONS}"), query, at)
}

fn exact(query: &str, at: &str, expected: &str) -> Number {
    match solve(query, at) {
        Reading::Value {
            value: Value::Number(number),
            ..
        } => {
            assert_eq!(number.key, expected, "{query} at {at}");
            assert!(number.exact, "{query} at {at}");
            number
        }
        other => panic!("{query} at {at}: {other:?}"),
    }
}

#[test]
fn feedback_is_an_error_but_its_residual_has_an_explicit_newton_step() {
    assert!(matches!(solve("feedback(0ₜ)", "0"), Reading::Error { .. }));
    exact("newton(residual, residual_prime, 0, 0)", "0", "0");
    exact("newton(residual, residual_prime, 0, 1)", "0", "2");
    exact("newton(residual, residual_prime, 0, 2)", "0", "2");
}

#[test]
fn sqrt_two_uses_exact_newton_and_bisection_steps() {
    let n = exact(
        "newton(square_minus_two, square_prime, 1, 5)",
        "0",
        "886731088897/627013566048",
    );
    assert_eq!(n.float, std::f64::consts::SQRT_2);
    let b = exact(
        "bisect(square_minus_two, 1, 2, 40)",
        "0",
        "3109888511975/2199023255552",
    );
    assert_eq!(b.float, 1.414213562372879);
}

#[test]
fn callers_choose_initial_estimates_brackets_and_step_counts() {
    exact("newton(square_minus_two, square_prime, 2, 0)", "0", "2");
    exact("newton(square_minus_two, square_prime, 2, 1)", "0", "3/2");
    exact("newton(square_minus_two, square_prime, 1, 2)", "0", "17/12");
    exact(
        "newton(square_minus_two, square_prime, 1, 2)",
        "7/3",
        "17/12",
    );
    exact("use_newton(2)", "7/3", "17/12");
    exact("use_bisect(2)", "7/3", "11/8");
    for (query, at, expected) in [
        ("bisect(square_minus_two, 1, 2, 0)", "0", "3/2"),
        ("bisect(square_minus_two, 1, 2, 1)", "0", "5/4"),
        ("bisect(square_minus_two, 1, 2, 2)", "0", "11/8"),
        ("bisect(reverse_square, 1, 2, 2)", "0", "11/8"),
        ("bisect(square_minus_two, 0, 2, 1)", "0", "3/2"),
        ("bisect(linear, 1, 2, 1)", "0", "5/4"),
        ("bisect(linear, 1, 2, 2)", "0", "11/8"),
        ("bisect(linear, 3/2, 2, 1)", "0", "13/8"),
        ("bisect(square_minus_two, 1, 2, 2)", "-5/3", "11/8"),
    ] {
        exact(query, at, expected);
    }
}

#[test]
fn ordinary_t_binding_does_not_change_steps_or_residual_anchors() {
    let source = format!("{LIBRARY}\n{FUNCTIONS}\nt: 100");
    for (query, expected) in [
        ("newton(square_minus_two, square_prime, 1, 2)", "17/12"),
        ("bisect(square_minus_two, 1, 2, 2)", "11/8"),
    ] {
        for at in ["0", "7/3"] {
            match read(&source, query, at) {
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
    }
}

#[test]
fn invalid_brackets_are_undefined_even_before_any_halving() {
    for query in [
        "bisect(square_minus_two, 2, 3, 0)",
        "bisect(square_minus_two, 2, 3, 1)",
        "bisect(square_minus_two, 0, 1, 1)",
        "bisect(square_minus_two, 2, 1, 0)",
        "bisect(square_minus_two, 2, 2, 0)",
        "bisect(tiny_positive, 1, 2, 0)",
    ] {
        assert!(
            matches!(solve(query, "0"), Reading::Undefined { .. }),
            "{query}"
        );
    }
    assert!(matches!(
        solve(
            "bisect(linear, 151/100, 149/100, 0)",
            "sqrt(1000000000000000000000000000000)"
        ),
        Reading::Undefined { .. }
    ));
}

#[test]
fn endpoint_roots_and_degenerate_root_brackets_remain_valid() {
    for (query, expected) in [
        ("bisect(linear, 3/2, 2, 0)", "7/4"),
        ("bisect(linear, 3/2, 2, 1)", "13/8"),
        ("bisect(linear, 1, 3/2, 1)", "11/8"),
        ("bisect(linear, 3/2, 3/2, 1)", "3/2"),
    ] {
        exact(query, "0", expected);
    }
}

#[test]
fn symbolic_bounds_retain_valid_and_undefined_cases() {
    for (query, valid, invalid) in [
        ("bisect(linear, lo, 2, 0)", "lo < 1.5", "lo > 1.5"),
        ("bisect(linear, 1, hi, 0)", "hi > 1.5", "hi < 1.5"),
    ] {
        let Reading::Cases { cases } = solve(query, "0") else {
            panic!("expected conditional bracket validity for {query}");
        };
        assert!(
            cases.iter().any(|case| {
                case.when.iter().any(|condition| condition.display == valid)
                    && matches!(
                        case.reading,
                        Reading::Value {
                            value: Value::Expression(_),
                            ..
                        }
                    )
            }),
            "{query}: {cases:?}"
        );
        assert!(
            cases.iter().any(|case| {
                case.when
                    .iter()
                    .any(|condition| condition.display == invalid)
                    && matches!(case.reading, Reading::Undefined { .. })
            }),
            "{query}: {cases:?}"
        );
        assert!(
            cases.iter().any(|case| {
                case.when
                    .iter()
                    .any(|condition| condition.display.ends_with("= 1.5"))
                    && matches!(
                        case.reading,
                        Reading::Value {
                            value: Value::Number(_),
                            ..
                        }
                    )
            }),
            "{query}: {cases:?}"
        );
    }
    let reading = solve("bisect(square_minus_two, lo, 2, 0)", "0");
    assert!(
        matches!(reading, Reading::Cases { .. } | Reading::Depends { .. }),
        "{reading:?}"
    );
}

#[test]
fn invalid_step_coordinates_and_zero_derivative_are_not_defaults() {
    for steps in ["-1", "1/2", "3/2"] {
        for query in [
            format!("newton(square_minus_two, square_prime, 1, {steps})"),
            format!("bisect(square_minus_two, 1, 2, {steps})"),
        ] {
            assert!(
                !matches!(solve(&query, "0"), Reading::Value { .. }),
                "{query}"
            );
        }
    }
    assert!(matches!(
        solve("newton(square_minus_two, square_prime, 0, 1)", "0"),
        Reading::Error { .. }
    ));
    exact("newton(no_residual, square_prime, 0, 0)", "0", "0");
    assert!(matches!(
        solve("newton(no_residual, square_prime, 1, 1)", "0"),
        Reading::Error { .. }
    ));
    assert!(matches!(
        solve("bisect(no_residual, 1, 2, 1)", "0"),
        Reading::Error { .. }
    ));
}

#[test]
fn definitions_must_be_explicitly_included_and_inputs_are_required() {
    let query = "newton(residual, residual_prime, 0, 1)";
    assert!(!matches!(
        read(FUNCTIONS, query, "0"),
        Reading::Value {
            value: Value::Number(_),
            ..
        }
    ));
    assert!(!matches!(
        read(FUNCTIONS, "bisect(square_minus_two, 1, 2, 1)", "0"),
        Reading::Value {
            value: Value::Number(_),
            ..
        }
    ));
    exact(query, "0", "2");
    let combined = format!(
        "{}\n{LIBRARY}\n{FUNCTIONS}",
        include_str!("../stdlib/solvers.isn")
    );
    assert!(matches!(
        read(&combined, query, "0"),
        Reading::Value {
            value: Value::Number(Number { key, exact: true, .. }),
            ..
        } if key == "2"
    ));
    for query in [
        "newton(residual, residual_prime, 0)",
        "bisect(square_minus_two, 1, 2)",
    ] {
        assert!(
            matches!(solve(query, "0"), Reading::Error { .. }),
            "{query}"
        );
    }
}
