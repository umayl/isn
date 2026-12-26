use isn::api::{Coordinate, Model, Reading, Value};
use isn::ast::{BinOp, Entry, ExprKind, Item};
use isn::lex::{lex, Tok};
use isn::parse::{parse, parse_value};

#[test]
fn tags_and_name_boundaries_follow_the_lexer() {
    let (tokens, diagnostics) = lex("_t xₜ max_temp aₜb x_t_t undefined_t");
    assert!(diagnostics.is_empty());
    assert_eq!(
        tokens.iter().map(|token| token.kind).collect::<Vec<_>>(),
        [
            Tok::Tag,
            Tok::Name,
            Tok::Tag,
            Tok::Name,
            Tok::Name,
            Tok::Tag,
            Tok::Name,
            Tok::Name,
            Tok::Tag,
            Tok::Tag,
            Tok::Undefined,
            Tok::Tag,
            Tok::Eof,
        ]
    );
    assert_eq!(
        tokens
            .iter()
            .filter(|token| token.kind == Tok::Name)
            .map(|token| token.text.as_str())
            .collect::<Vec<_>>(),
        ["x", "max_temp", "a", "b", "x"]
    );

    let parsed = parse("s(max_temp, x_t_t) { [=>] : 1, }");
    assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
    let Item::Stream(stream) = &parsed.file.items[0] else { panic!() };
    assert_eq!(stream.params[0].name.name, "max_temp");
    assert_eq!(stream.params[1].name.name, "x");
    assert_eq!(stream.params[1].name.tags.len(), 2);

    let (_, bare_tag_errors) = parse_value("_t");
    assert_eq!(bare_tag_errors.len(), 1);
    let (_, embedded_tag_errors) = parse_value("aₜb");
    assert_eq!(embedded_tag_errors.len(), 1);
}

#[test]
fn whitespace_before_tags_is_valid_in_each_tag_position() {
    let parsed = parse(
        "s(x _t, yₜ) {\n    [x _t => y _t] : value _t + call() _t,\n    key _t: value _t,\n}\n",
    );
    assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
    let Item::Stream(stream) = &parsed.file.items[0] else { panic!() };
    assert!(stream.params.iter().all(|param| param.is_anchor()));
    assert!(matches!(&stream.body.entries[0], Entry::Scoped { .. }));
    assert!(matches!(&stream.body.entries[1], Entry::Keyed { .. }));
}

#[test]
fn superscript_powers_parse_as_powers() {
    let (positive, diagnostics) = parse_value("3²");
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert!(matches!(positive.kind, ExprKind::Bin(BinOp::Pow, _, _)));

    let (negative, diagnostics) = parse_value("x⁻¹");
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let ExprKind::Bin(BinOp::Pow, _, exponent) = &negative.kind else { panic!() };
    assert!(matches!(exponent.kind, ExprKind::Neg(_)));
}

#[test]
fn layout_ends_bindings_but_not_values_inside_brackets() {
    let parsed = parse("first: { a: 1,\n b: 2, }\nsecond: 3\n");
    assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
    assert_eq!(parsed.file.items.len(), 2);

    let separated_call = parse("first: f\n(1): 2\n");
    assert_eq!(separated_call.file.items.len(), 1);
    assert!(!separated_call.diags.is_empty());

    let (_, postfix_call_errors) = parse_value("f\n(1)");
    assert_eq!(postfix_call_errors.len(), 1);

    let block_entry_call = parse("s() {\n    child\n    (2),\n}\n");
    assert!(block_entry_call.diags.is_empty(), "{:?}", block_entry_call.diags);
    let Item::Stream(stream) = &block_entry_call.file.items[0] else { panic!() };
    assert!(matches!(&stream.body.entries[0], Entry::Call { .. }));
}

#[test]
fn parameterized_bindings_accept_multiline_tagged_inputs() {
    let parsed = parse(
        "f(\n    x_t, // anchor input\n    // comments and newlines are allowed between inputs\n    y,\n): x + y\n",
    );
    assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
    let Item::Stream(stream) = &parsed.file.items[0] else {
        panic!()
    };
    assert_eq!(stream.params.len(), 2);
    assert_eq!(stream.params[0].name.name, "x");
    assert!(stream.params[0].is_anchor());
    assert_eq!(stream.params[1].name.name, "y");
    assert!(!stream.params[1].is_anchor());
}

#[test]
fn parameterized_binding_reads_like_its_block_form() {
    let read = |source: &str| {
        let model = Model::compile(source);
        assert!(
            model.diagnostics().is_empty(),
            "{:?}",
            model.diagnostics()
        );
        let query = model.query("f(7)").unwrap();
        match query.read(&Coordinate::integer(0), None) {
            Reading::Value {
                value: Value::Number(number),
                ..
            } => number.key,
            other => panic!("expected a numeric reading, got {other:?}"),
        }
    };

    let shorthand = read("f(x): x\n");
    let block = read("f(x) { [⇒] : x, }\n");
    assert_eq!(shorthand, "7");
    assert_eq!(shorthand, block);
}

#[test]
fn multiline_nested_binding_rhs_stops_before_the_next_definition() {
    let parsed = parse(
        "result: {\n    nested: {\n        value: 1,\n    },\n    called: identity(\n        2,\n    ),\n}\nafter: 3\n",
    );
    assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
    assert_eq!(parsed.file.items.len(), 2);
    let Item::Binding(result) = &parsed.file.items[0] else {
        panic!()
    };
    assert_eq!(result.name.name, "result");
    assert!(matches!(result.value.kind, ExprKind::Block(_)));
    let Item::Binding(after) = &parsed.file.items[1] else {
        panic!()
    };
    assert_eq!(after.name.name, "after");
}

#[test]
fn block_values_reject_parameterized_declarations() {
    let parsed = parse("outer: {\n    inner(x): x,\n}\n");
    assert!(
        parsed
            .diags
            .iter()
            .any(|diagnostic| diagnostic.message == "expected `,` or `}`, found `:`"),
        "{:?}",
        parsed.diags
    );
}
