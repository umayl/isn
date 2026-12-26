use isn::api::{Coordinate, Model, Reading, Severity, Value};

#[test]
fn disjoint_in_parent_does_not_make_shifted_reads_order_independent() {
    for (entries, expected) in [
        ("[=>]: h(x_t + 1_t) + 1, [1_t]: 7", "8"),
        ("[1_t]: 7, [=>]: h(x_t + 1_t) + 1", "9"),
    ] {
        let source = format!(
            "s(x_t) {{ {entries} }}\nh() {{ [=>]: s(1_t), [2_t]: 7 }}\nouter() {{ [0_t]: s(0_t) }}\n"
        );
        let model = Model::compile(&source);
        let errors: Vec<_> = model
            .diagnostics()
            .iter()
            .filter(|diagnostic| diagnostic.severity == Severity::Error)
            .collect();
        assert!(errors.is_empty(), "{errors:#?}");
        let query = model
            .query("outer")
            .unwrap_or_else(|diagnostics| panic!("{diagnostics:#?}"));
        match query.read(&Coordinate::integer(0), Some(1000)) {
            Reading::Value {
                value: Value::Number(number),
                ..
            } => {
                assert!(number.exact, "{number:?}");
                assert_eq!(number.key, expected);
            }
            other => panic!("expected exact {expected}, got {other:?}"),
        }
    }
}
