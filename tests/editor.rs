use isn::api::{Request, respond};
use serde_json::{Value, json};

fn request(value: Value) -> Value {
    let request: Request = serde_json::from_value(value).unwrap();
    serde_json::to_value(respond(&request)).unwrap()
}

fn position(source: &str, needle: &str, offset: usize) -> Value {
    let byte = source.find(needle).unwrap() + offset;
    let prefix = &source[..byte];
    let line = prefix.bytes().filter(|b| *b == b'\n').count();
    let text = prefix.rsplit('\n').next().unwrap();
    json!({"line": line, "character": text.encode_utf16().count()})
}

fn hover(source: &str, needle: &str, offset: usize, query: Option<&str>, at: &str) -> Value {
    let mut pos = position(source, needle, offset);
    pos["at"] = json!(at);
    if let Some(query) = query {
        pos["query"] = json!(query);
    }
    request(json!({"source": source, "hover": pos}))
}

fn definition(source: &str, needle: &str, offset: usize) -> Value {
    request(json!({"source": source, "definition": position(source, needle, offset)}))
}

#[test]
fn combined_editor_queries_preserve_shadowed_input_resolution() {
    let source = "x: 100\ntwice(a_t, x) {\n [a_t => a_t+2_t]: x,\n}\nuse() {\n [=>]: twice(0_t, 4),\n}\n";
    let input = position(source, ": x,", 2);
    let mut hover_position = input.clone();
    hover_position["at"] = json!("1");
    hover_position["query"] = json!("twice(0_t, 4)");
    let combined = request(json!({
        "source": source, "query": "use", "at": "1",
        "semantic_tokens": true, "hover": hover_position, "definition": input
    }));
    assert_eq!(combined["display"], "4");
    assert_eq!(combined["hover"]["display"], "4");
    assert_eq!(combined["definition"]["line"], 2);
    assert_eq!(combined["definition"]["col"], 12);
    assert!(combined["semantic_tokens"].as_array().unwrap().iter().any(|token|
        token["kind"] == "valueInput" && token["span"]["start"] == input
    ));
    assert_eq!(combined["hover"], hover(source, ": x,", 2, Some("twice(0_t, 4)"), "1")["hover"]);
    assert_eq!(combined["definition"], definition(source, ": x,", 2)["definition"]);
}

#[test]
fn hover_reads_the_selected_stream_and_navigates_to_the_winner() {
    let source = "x() {\n [0_t => 1_t]: 10,\n [1_t]: 20,\n}\n";
    let response = request(json!({"source": source, "hover": {"line": 0, "character": 0, "at": "1"}}));
    let hover = &response["hover"];
    assert_eq!(hover["display"], "20");
    assert_eq!(hover["reading"]["kind"], "value");
    assert_eq!(hover["definition"], hover["reading"]["from"]);
    assert_eq!(hover["definition"]["line"], 3);
    assert_eq!(hover["range"]["in"], "source");
    assert_eq!(hover["range"]["col"], 1);
    let gap = request(json!({"source": source, "hover": {"line": 0, "character": 0, "at": "2"}}));
    assert_eq!(gap["hover"]["reading"]["kind"], "gap");
    assert!(gap["hover"]["definition"].is_null());
    let undefined = request(json!({"source": "x() {\n [=>]: undefined,\n}\n", "hover": {
        "line": 0, "character": 0, "at": "0"
    }}));
    assert_eq!(undefined["hover"]["reading"]["kind"], "undefined");
    assert_eq!(undefined["hover"]["definition"]["line"], 2);
    assert!(undefined["hover"]["definition"]["start"].as_u64().unwrap()
        < undefined["hover"]["reading"]["from"]["start"].as_u64().unwrap());
}

#[test]
fn instances_free_names_and_unsupported_positions_are_distinguished() {
    let source = "light(a_t) {\n [a_t =>]: falling,\n}\n";
    let without_instance = request(json!({"source": source, "hover": {"line": 0, "character": 1, "at": "2"}}));
    assert!(without_instance["hover"].is_null());
    let instance = request(json!({"source": source, "hover": {
        "line": 0, "character": 1, "at": "2", "query": "light(0_t)"
    }}));
    assert_eq!(instance["hover"]["display"], "falling");
    assert_eq!(instance["hover"]["definition"]["line"], 2);
    let different = request(json!({"source": source, "hover": {
        "line": 0, "character": 1, "at": "2", "query": "other"
    }}));
    assert!(different["hover"].is_null());
    let free = request(json!({"source": source, "hover": {
        "line": 1, "character": 11, "at": "2", "query": "light(0_t)"
    }}));
    assert_eq!(free["hover"]["display"], "falling");
    assert!(free["hover"]["definition"].is_null());
    let input = request(json!({"source": source, "hover": {"line": 1, "character": 2, "at": "2"}}));
    assert!(input["hover"].is_null());
    let unicode = request(json!({"source": "x() {\n [0ₜ ⇒] : falling,\n}\n", "hover": {
        "line": 1, "character": 11, "at": "2"
    }}));
    assert_eq!(unicode["hover"]["display"], "falling");
    assert_eq!(unicode["hover"]["range"]["col"], 11);
    assert!(unicode["hover"]["range"]["start"].as_u64().unwrap() > 17);
}

#[test]
fn name_resolution_shadowing_and_calls_use_actual_frames() {
    let source = "x: 100\ntwice(a_t, x) {\n [a_t => a_t+2_t]: x,\n}\nuse() {\n [=>]: twice(0_t, 4),\n}\n";
    let call_def = definition(source, "twice(0_t", 1);
    assert_eq!(call_def["definition"]["line"], 2);
    assert_eq!(call_def["definition"]["col"], 1);
    let call = hover(source, "twice(0_t", 1, None, "1");
    assert_eq!(call["hover"]["display"], "4");
    assert_eq!(call["hover"]["definition"]["line"], 3);

    let input_def = definition(source, ": x,", 2);
    assert_eq!(input_def["definition"]["line"], 2);
    assert_eq!(input_def["definition"]["col"], 12);
    let input = hover(source, ": x,", 2, Some("twice(0_t, 4)"), "1");
    assert_eq!(input["hover"]["display"], "4");
    assert!(input["hover"]["definition"].is_null());
    let declaration = hover(source, "x) {", 0, Some("twice(0_t, 4)"), "1");
    assert_eq!(declaration["hover"]["display"], "4");
    let anchor = hover(source, "a_t =>", 1, Some("twice(0_t, 4)"), "1");
    assert_eq!(anchor["hover"]["display"], "0");
    assert_eq!(definition(source, "a_t =>", 1)["definition"]["line"], 2);
    assert!(hover(source, ": x,", 2, None, "1")["hover"].is_null());
    assert!(hover(source, ": x,", 2, Some("use"), "1")["hover"].is_null());
}

#[test]
fn nested_children_names_unicode_and_static_definitions() {
    let source = "α: 7\ntwo() { [=>]: α, }\ncontainer() {\n [=>]: { group: { speed: 4 }, two() },\n}\n";
    let name = definition(source, ": α", 2);
    assert_eq!(name["definition"]["line"], 1);
    assert_eq!(name["definition"]["col"], 1);
    let actual = hover(source, ": α", 2, None, "0");
    assert_eq!(actual["hover"]["display"], "7");
    assert_eq!(actual["hover"]["definition"]["line"], 1);
    let child = hover(source, "speed:", 1, None, "0");
    assert_eq!(child["hover"]["display"], "4");
    assert_eq!(child["hover"]["definition"]["line"], 4);
    assert_eq!(definition(source, "speed:", 0)["definition"]["line"], 4);
    let call = hover(source, "two() },", 1, None, "0");
    assert_eq!(call["hover"]["display"], "7");
    assert_eq!(definition(source, "two() },", 1)["definition"]["line"], 2);
    let free = "x() { [=>]: unknown, }";
    assert!(definition(free, "unknown", 0)["definition"].is_null());
    assert_eq!(hover(free, "unknown", 0, None, "0")["hover"]["display"], "unknown");
    let undefined = "x() { [=>]: { nested: undefined }, }";
    let result = hover(undefined, "nested:", 0, None, "0");
    assert_eq!(result["hover"]["reading"]["kind"], "undefined");
    assert_eq!(result["hover"]["definition"]["start"], 14);
}

#[test]
fn stream_inputs_are_resolved_without_treating_them_as_values() {
    let source = "real() { [=>]: 8, }\nouter(s) { [=>]: s(2_t), }\n";
    let call = hover(source, "s(2_t)", 0, Some("outer(real)"), "0");
    assert_eq!(call["hover"]["display"], "8");
    assert_eq!(call["hover"]["definition"]["line"], 1);
    let lexical = definition(source, "s(2_t)", 0);
    assert_eq!(lexical["definition"]["line"], 2);
    assert_eq!(lexical["definition"]["col"], 7);
    let declaration = hover(source, "s) {", 0, Some("outer(real)"), "0");
    assert!(declaration["hover"].is_null());
}

#[test]
fn unevaluated_and_ambiguous_occurrences_are_not_invented() {
    let source = "f(a_t) {\n [a_t =>]: inside,\n [=>]: 9,\n}\n";
    assert!(hover(source, "inside", 0, Some("f(0_t)"), "1")["hover"].is_null());
    assert!(definition(source, "inside", 0)["definition"].is_null());
    let source = "f(a_t) {\n [a_t =>]: inside,\n}\n";
    assert!(hover(source, "inside", 0, Some("f(free_t)"), "1")["hover"].is_null());
    let recursive = "f(a_t, n) {\n [=>]: n,\n [a_t + 1_t =>]: f(a_t + 1_t, n + 1),\n}\n";
    let observed = hover(recursive, "n + 1", 0, Some("f(0_t, 0)"), "3");
    assert!(observed["hover"].is_null());
}

#[test]
fn standalone_cr_positions_are_consistent_with_source_spans() {
    let source = "x() {\r [=>]: symbol,\r}";
    let declaration = request(json!({"source": source, "hover": {"line": 0, "character": 0, "at": "0"}}));
    assert_eq!(declaration["hover"]["definition"]["line"], 2);
    let at = request(json!({"source": source, "hover": {"line": 1, "character": 7, "at": "0"}}));
    assert_eq!(at["hover"]["display"], "symbol");
    assert_eq!(at["hover"]["range"]["line"], 2);
    assert_eq!(at["hover"]["range"]["col"], 8);
    let old = request(json!({"source": ""}));
    assert!(old.get("definition").is_none());
}

#[test]
fn uncertain_winners_and_blocks_have_no_single_definition() {
    let source = "x() {\n [=>]: 1,\n [a_t =>]: 1,\n}\n";
    let response = request(json!({"source": source, "hover": {"line": 0, "character": 0, "at": "0"}}));
    assert_eq!(response["hover"]["reading"]["kind"], "cases");
    assert!(response["hover"]["definition"].is_null());
    let ordinary = request(json!({"source": source, "query": "x", "at": "0"}));
    assert_eq!(ordinary["reading"]["kind"], "value");
    let same_winner = "y() {\n [=>]: 1,\n [a_t =>]: 2,\n}\nx() { [=>]: y, }\n";
    let conditional = hover(same_winner, "x()", 0, None, "0");
    assert_eq!(conditional["hover"]["reading"]["kind"], "cases");
    assert_eq!(conditional["hover"]["definition"]["line"], 5);
    let block = request(json!({"source": "x() {\n [=>]: {a: 1},\n}\n", "hover": {
        "line": 0, "character": 0, "at": "0"
    }}));
    assert_eq!(block["hover"]["reading"]["value"]["type"], "block");
    assert!(block["hover"]["definition"].is_null());
}

#[test]
fn invalid_inputs_budget_and_utf16_positions_are_handled() {
    let source = "// 😀\r\nx() {\r\n [=>]: 1,\r\n}\r\n";
    let surrogate = request(json!({"source": source, "hover": {"line": 0, "character": 4, "at": "0"}}));
    assert!(surrogate["hover"].is_null());
    let valid = request(json!({"source": source, "hover": {"line": 1, "character": 0, "at": "0"}}));
    assert_eq!(valid["hover"]["range"]["line"], 2);
    assert_eq!(valid["hover"]["range"]["start"], 9);
    let exhausted = request(json!({"source": source, "budget": 0, "hover": {"line": 1, "character": 0, "at": "0"}}));
    assert_eq!(exhausted["hover"]["reading"]["kind"], "unfinished");
    assert!(exhausted["hover"]["definition"].is_null());
    let exhausted_coordinate = request(json!({"source": source, "budget": 0, "hover": {
        "line": 1, "character": 0, "at": "x"
    }}));
    assert!(exhausted_coordinate["hover"].is_null());
    assert!(!exhausted_coordinate["diagnostics"].as_array().unwrap().is_empty());
    let bad_coordinate = request(json!({"source": source, "hover": {"line": 1, "character": 0, "at": ")"}}));
    assert!(bad_coordinate["hover"].is_null());
    assert_eq!(bad_coordinate["diagnostics"][0]["labels"][0]["span"]["in"], "at");
    let bad_query = request(json!({"source": source, "hover": {
        "line": 1, "character": 0, "at": "0", "query": "x("
    }}));
    assert!(bad_query["hover"].is_null());
    assert_eq!(bad_query["diagnostics"][0]["labels"][0]["span"]["in"], "query");
    let bad_source = request(json!({"source": "x() { [=>]: 1, }\nx() { [=>]: 2, }", "hover": {
        "line": 0, "character": 0, "at": "0"
    }}));
    assert!(bad_source["hover"].is_null());
    assert!(!bad_source["diagnostics"].as_array().unwrap().is_empty());
    let old = request(json!({"source": ""}));
    assert!(old.get("hover").is_none());
}
