use isn::api::{Coordinate, Model, Reading, Value};

fn logic() -> String {
    format!(
        "{}\n{}",
        include_str!("../stdlib/arithmetic.isn"),
        include_str!("../stdlib/logic.isn")
    )
}

fn number(source: &str, query: &str) -> Value {
    let model = Model::compile(source);
    match model
        .query(query)
        .unwrap_or_else(|diagnostics| panic!("{diagnostics:#?}"))
        .read(&Coordinate::integer(0), None)
    {
        Reading::Value { value, .. } => value,
        other => panic!("{query} did not produce a value: {other:?}"),
    }
}

fn exact(source: &str, query: &str, expected: &str) {
    match number(source, query) {
        Value::Number(number) => {
            assert_eq!(number.key, expected, "{query}");
            assert!(number.exact, "{query} should stay exact");
        }
        other => panic!("{query} returned {other:?}"),
    }
}

#[test]
fn equality_reads_exactly_at_equal_rational_values() {
    let source = logic();
    for (query, expected) in [
        ("eq(3, 3)", "1"),
        ("eq(3, 4)", "0"),
        ("eq(-3, -3)", "1"),
        ("eq(1/3, 2/6)", "1"),
        ("eq(0, 1/1000000)", "0"),
    ] {
        exact(&source, query, expected);
    }
}

#[test]
fn not_breaks_and_or_match_their_boolean_arithmetic() {
    let source = format!(
        "{}\nand_probe(p, q) {{ [⇒] : p·q, }}\nor_probe(p, q) {{ [⇒] : p + q - p·q, }}",
        logic()
    );

    exact(&source, "not(0)", "1");
    exact(&source, "not(1)", "0");

    for (p, q, both, either, broken) in [
        (0, 0, "0", "0", "0"),
        (0, 1, "0", "1", "0"),
        (1, 0, "0", "1", "1"),
        (1, 1, "1", "1", "0"),
    ] {
        exact(&source, &format!("and_probe({p}, {q})"), both);
        exact(&source, &format!("or_probe({p}, {q})"), either);
        exact(&source, &format!("breaks({p}, {q})"), broken);
    }
}

#[test]
fn existing_fret_example_keeps_its_implication_readings() {
    let source = include_str!("../examples/fret_fsm.isn");
    exact(source, "implies(1, 0)", "0");
    exact(source, "implies(1, 1)", "1");
}
