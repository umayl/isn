use isn::api::{Coordinate, Model, Reading, Request, Value, respond};

#[test]
fn warning_is_propagated_and_the_free_name_stays_symbolic() {
    let model = Model::compile("falling: -9.8\ns() {\n [=>] : fallng,\n}\n");
    assert_eq!(model.diagnostics().len(), 1);
    assert_eq!(model.diagnostics()[0].code, "likely-typo");
    assert!(model.diagnostics()[0].fixes.is_empty());

    match model
        .query("s")
        .unwrap()
        .read(&Coordinate::integer(0), None)
    {
        Reading::Value {
            value: Value::Expression(expression),
            ..
        } => {
            assert_eq!(expression.key, "fallng");
            assert_eq!(expression.names, ["fallng"]);
        }
        other => panic!("warning prevented the symbolic reading: {other:?}"),
    }
}

#[test]
fn json_response_propagates_warning_without_losing_the_reading() {
    let response = respond(&Request {
        source: "falling: -9.8\ns() {\n [=>] : fallng,\n}\n".into(),
        query: Some("s".into()),
        at: Some("0".into()),
        ..Request::default()
    });
    assert_eq!(response.diagnostics.len(), 1);
    assert_eq!(response.diagnostics[0].code, "likely-typo");
    assert!(response.reading.is_some());
}

#[test]
fn public_api_warns_in_scope_endpoints_but_not_for_malformed_source() {
    let model = Model::compile("falling: 1\ns(falling) {\n [fallng => fallng] : 2,\n}\n");
    assert_eq!(model.diagnostics().len(), 2);
    assert!(model
        .diagnostics()
        .iter()
        .all(|diagnostic| diagnostic.code == "likely-typo"));

    let model = Model::compile("falling: 1\ns() {\n [=>] : fallng\n");
    assert!(!model
        .diagnostics()
        .iter()
        .any(|diagnostic| diagnostic.code == "likely-typo"));
}

#[test]
fn long_unicode_names_support_each_edit_and_ambiguous_matches() {
    let prefix = "a".repeat(4096);
    let suffix = "b".repeat(4096);
    let target = format!("{prefix}é{suffix}");
    for typo in [
        format!("{prefix}éx{suffix}"),
        format!("{prefix}{suffix}"),
        format!("{prefix}ø{suffix}"),
    ] {
        let model = Model::compile(&format!("{target}: 1\nreader() {{ [=>] : {typo}, }}\n"));
        assert_eq!(model.diagnostics().len(), 1);
        assert_eq!(model.diagnostics()[0].code, "likely-typo");
        assert!(model.diagnostics()[0].message.contains(&target));
        assert!(model.diagnostics()[0].fixes.is_empty());
    }

    let two_edits = format!("{prefix}øx{suffix}");
    let model = Model::compile(&format!("{target}: 1\nreader() {{ [=>] : {two_edits}, }}\n"));
    assert!(model.diagnostics().is_empty());

    let other = format!("{prefix}ø{suffix}");
    let free = format!("{prefix}{suffix}");
    let model = Model::compile(&format!(
        "{target}: 1\n{other}: 2\nreader() {{ [=>] : {free}, }}\n"
    ));
    assert!(model.diagnostics().is_empty());
}
