use isn::api::Request;
use isn::api::{
    Coordinate, CoverageOutcome, DependencyKind, DependencyNode, ExecutionCoordinate, Model,
    Reading, Upflow, Value, respond,
};
use serde_json::json;

const TOTAL: &str = "xs() {\n\
    [0_t] : 3,\n\
    [1_t] : 1,\n\
    [2_t] : 4,\n\
}\n\
total() {\n\
    [=>] : 0,\n\
    [0_t] : total(-1_t) + xs(0_t), [1_t] : total(0_t) + xs(1_t), [2_t] : total(1_t) + xs(2_t),\n\
}\n";

fn completed(source: &str, query: &str, at: i64) -> (Reading, Vec<usize>, Vec<DependencyNode>) {
    let model = Model::compile(source);
    assert!(model.diagnostics().is_empty(), "{:?}", model.diagnostics());
    let query = model.query(query).unwrap();
    match query.upflow(&Coordinate::integer(at), Some(100)) {
        Upflow::Complete {
            reading,
            roots,
            nodes,
        } => (reading, roots, nodes),
        other => panic!("expected a complete upflow, got {other:?}"),
    }
}

fn node(nodes: &[DependencyNode], id: usize) -> &DependencyNode {
    &nodes[id]
}

fn number(reading: &Reading) -> &str {
    let Reading::Value {
        value: Value::Number(number),
        ..
    } = reading
    else {
        panic!("expected a numeric reading, got {reading:?}");
    };
    &number.key
}

fn reading_from(reading: &Reading) -> Option<isn::api::Span> {
    match reading {
        Reading::Value { from, .. } => *from,
        Reading::Undefined { from } => Some(*from),
        _ => None,
    }
}

fn at(node: &DependencyNode) -> &str {
    let ExecutionCoordinate::Value {
        value: Value::Number(number),
    } = &node.at
    else {
        panic!("expected a numeric coordinate, got {:?}", node.at);
    };
    &number.key
}

#[test]
fn upflow_matches_the_nested_total_tree_and_keeps_winning_lines() {
    let (reading, roots, nodes) = completed(TOTAL, "total", 2);
    assert_eq!(number(&reading), "8");
    assert_eq!(roots.len(), 1);

    let total_2 = node(&nodes, roots[0]);
    assert_eq!(
        (&*total_2.stream, at(total_2), total_2.from.unwrap().line),
        ("total", "2", 8)
    );
    assert_eq!(number(&total_2.reading), "8");
    assert_eq!(total_2.dependencies.len(), 2);

    let total_1 = node(&nodes, total_2.dependencies[0]);
    let xs_2 = node(&nodes, total_2.dependencies[1]);
    assert_eq!(
        (&*total_1.stream, at(total_1), total_1.from.unwrap().line),
        ("total", "1", 8)
    );
    assert_eq!(
        (&*xs_2.stream, at(xs_2), xs_2.from.unwrap().line),
        ("xs", "2", 4)
    );
    assert_eq!(number(&xs_2.reading), "4");

    let total_0 = node(&nodes, total_1.dependencies[0]);
    let xs_1 = node(&nodes, total_1.dependencies[1]);
    assert_eq!(
        (&*total_0.stream, at(total_0), total_0.from.unwrap().line),
        ("total", "0", 8)
    );
    assert_eq!(
        (&*xs_1.stream, at(xs_1), xs_1.from.unwrap().line),
        ("xs", "1", 3)
    );

    let base = node(&nodes, total_0.dependencies[0]);
    let xs_0 = node(&nodes, total_0.dependencies[1]);
    assert_eq!(
        (&*base.stream, at(base), base.from.unwrap().line),
        ("total", "-1", 7)
    );
    assert!(base.dependencies.is_empty());
    assert_eq!(
        (&*xs_0.stream, at(xs_0), xs_0.from.unwrap().line),
        ("xs", "0", 2)
    );
}

#[test]
fn upflow_references_cached_dependencies_across_distinct_call_sites() {
    let source = "leaf() {\n\
    [⇒] : 1,\n\
}\n\
mid() {\n\
    [⇒] : leaf() + 1,\n\
}\n\
root() {\n\
    [⇒] : mid() + mid(),\n\
}\n";
    let (reading, roots, nodes) = completed(source, "root", 0);
    assert_eq!(number(&reading), "4");
    let dependencies = &node(&nodes, roots[0]).dependencies;
    assert_eq!(dependencies.len(), 2);
    let first = node(&nodes, dependencies[0]);
    let second = node(&nodes, dependencies[1]);
    assert_eq!(first.stream, "mid");
    assert_eq!(second.stream, "mid");
    assert_ne!(first.span.start, second.span.start);
    assert_eq!(
        nodes.len(),
        4,
        "the cached descendant is referenced, not copied"
    );
    assert_eq!(first.cached_from, None);
    assert_eq!(second.cached_from, Some(dependencies[0]));
    assert!(second.dependencies.is_empty());
    assert_eq!(first.dependencies.len(), 1);
    assert_eq!(node(&nodes, first.dependencies[0]).stream, "leaf");
    assert_eq!(node(&nodes, first.dependencies[0]).from.unwrap().line, 2);
}

#[test]
fn upflow_retains_gap_and_error_outcomes_at_the_reads_that_caused_them() {
    let sparse = "xs() {\n    [0_t] : 3,\n}\ntotal() {\n    [=>] : 0,\n    [0_t] : total(-1_t) + xs(0_t), [1_t] : total(0_t) + xs(1_t),\n}\n";
    let (reading, roots, nodes) = completed(sparse, "total", 1);
    assert!(matches!(reading, Reading::Error { .. }));
    let total = node(&nodes, roots[0]);
    assert_eq!(total.stream, "total");
    assert_eq!(total.from.unwrap().line, 6);
    assert!(matches!(total.reading, Reading::Error { .. }));
    assert_eq!(total.dependencies.len(), 2);
    let previous = node(&nodes, total.dependencies[0]);
    let gap = node(&nodes, total.dependencies[1]);
    assert_eq!(previous.stream, "total");
    assert_eq!(number(&previous.reading), "3");
    assert_eq!((&*gap.stream, at(gap)), ("xs", "1"));
    assert!(matches!(gap.reading, Reading::Gap { .. }));
    assert!(gap.from.is_none());

    let (gap_reading, gap_roots, gap_nodes) = completed(sparse, "xs", 1);
    assert!(matches!(gap_reading, Reading::Gap { .. }));
    assert_eq!(gap_roots.len(), 1);
    assert!(matches!(
        node(&gap_nodes, gap_roots[0]).reading,
        Reading::Gap { .. }
    ));
}

#[test]
fn json_upflow_is_opt_in_and_reports_unavailable_execution_states() {
    let request = Request {
        source: TOTAL.into(),
        query: Some("total".into()),
        at: Some("2".into()),
        ..Default::default()
    };
    let ordinary = serde_json::to_value(respond(&request)).unwrap();
    assert!(ordinary.get("upflow").is_none());

    let opted_in = Request {
        upflow: true,
        ..request
    };
    let response = serde_json::to_value(respond(&opted_in)).unwrap();
    assert_eq!(response["reading"]["value"]["key"], json!("8"));
    assert_eq!(response["upflow"]["kind"], "complete");
    let root_id = response["upflow"]["roots"][0].as_u64().unwrap() as usize;
    assert_eq!(response["upflow"]["nodes"][root_id]["stream"], "total");
    assert_eq!(response["upflow"]["nodes"][root_id]["from"]["line"], 8);

    let unfinished = Model::compile(TOTAL)
        .query("total")
        .unwrap()
        .upflow(&Coordinate::integer(2), Some(1));
    assert!(matches!(unfinished, Upflow::Unfinished { .. }));
}

#[test]
fn stream_argument_reads_are_nested_under_the_call_that_uses_them() {
    let source = "input() {\n\
    [⇒] : 3,\n\
}\n\
twice(x) {\n\
    [⇒] : x + x,\n\
}\n\
root() {\n\
    [⇒] : twice(input()),\n\
}\n";
    let (reading, roots, nodes) = completed(source, "root", 0);
    assert_eq!(number(&reading), "6");
    let root = node(&nodes, roots[0]);
    assert_eq!(root.stream, "root");
    assert_eq!(root.dependencies.len(), 1);

    let twice = node(&nodes, root.dependencies[0]);
    assert_eq!(twice.stream, "twice");
    assert_eq!(twice.kind, DependencyKind::Value);
    assert_eq!(twice.dependencies.len(), 1);

    let input = node(&nodes, twice.dependencies[0]);
    assert_eq!(input.stream, "input");
    assert_eq!(input.kind, DependencyKind::Argument);
    assert_eq!(number(&input.reading), "3");
}

#[test]
fn scope_endpoint_reads_are_marked_as_coverage_not_value_dependencies() {
    let source = "inner() {\n\
    [⇒] : 2,\n\
}\n\
endpoint() {\n\
    [⇒] : inner(),\n\
}\n\
x() {\n\
    [⇒] : 0,\n\
    [0_t ⇒ endpoint()] : 1,\n\
}\n";
    let (fallback, roots, nodes) = completed(source, "x", 3);
    assert_eq!(number(&fallback), "0");
    let x = node(&nodes, roots[0]);
    assert_eq!(x.from.unwrap().line, 8);
    assert_eq!(x.dependencies.len(), 1);
    let endpoint = node(&nodes, x.dependencies[0]);
    assert_eq!(endpoint.stream, "endpoint");
    assert_eq!(endpoint.kind, DependencyKind::Coverage);
    let check = endpoint.coverage.unwrap();
    assert_eq!(check.entry.line, 9);
    assert_eq!(check.outcome, CoverageOutcome::DoesNotCover);
    assert_eq!(endpoint.dependencies.len(), 1);
    let inner = node(&nodes, endpoint.dependencies[0]);
    assert_eq!(inner.stream, "inner");
    assert_eq!(inner.kind, DependencyKind::Value);

    let (winning, roots, nodes) = completed(source, "x", 1);
    assert_eq!(number(&winning), "1");
    let endpoint = node(&nodes, node(&nodes, roots[0]).dependencies[0]);
    assert_eq!(endpoint.coverage.unwrap().outcome, CoverageOutcome::Covers);
}

#[test]
fn per_key_block_provenance_is_not_collapsed_to_one_winner_span() {
    let source = "leaf() {\n\
    [⇒] : 9,\n\
}\n\
object() {\n\
    [⇒] : { a: leaf(), b: leaf(), nested: { old: 2 } },\n\
    [⇒] : { a: 3, c: 4, nested: { new: 5 } },\n\
}\n";
    let (reading, roots, nodes) = completed(source, "object", 0);
    let object = node(&nodes, roots[0]);
    assert!(
        object.from.is_none(),
        "a per-key merge has no single winner span"
    );
    assert!(reading_from(&object.reading).is_none());
    assert!(reading_from(&reading).is_none());
    let ordinary = Model::compile(source)
        .query("object")
        .unwrap()
        .read(&Coordinate::integer(0), Some(100));
    assert_eq!(
        reading_from(&ordinary).unwrap().line,
        6,
        "ordinary reading provenance is unchanged"
    );
    let leaves: Vec<_> = object
        .dependencies
        .iter()
        .map(|id| node(&nodes, *id))
        .filter(|node| node.stream == "leaf")
        .collect();
    assert_eq!(leaves.len(), 1, "only the unshadowed `b` call contributes");
    let b_call = source.find("b: leaf()").unwrap() + "b: ".len();
    assert_eq!(leaves[0].span.start, b_call);

    let Reading::Value {
        value: Value::Block { entries },
        ..
    } = reading
    else {
        panic!("expected a block reading");
    };
    let sources: Vec<_> = entries
        .iter()
        .map(|entry| {
            (
                entry.key.as_str(),
                reading_from(&entry.reading).map(|span| span.line),
            )
        })
        .collect();
    assert_eq!(
        sources,
        [
            ("a", Some(6)),
            ("b", Some(5)),
            ("nested", None),
            ("c", Some(6))
        ]
    );
    let nested = entries.iter().find(|entry| entry.key == "nested").unwrap();
    assert!(reading_from(&nested.reading).is_none());
    let Reading::Value {
        value: Value::Block { entries },
        ..
    } = &nested.reading
    else {
        panic!("expected a nested block reading");
    };
    assert_eq!(entries.len(), 1);
    assert_eq!(entries[0].key, "new");
    assert_eq!(reading_from(&entries[0].reading).unwrap().line, 6);
}

#[test]
fn losing_unkeyed_block_reads_are_marked_as_fallback_checks() {
    let source = "a() {\n\
    [1_t] : 9,\n\
}\n\
object() {\n\
    [⇒] : { a: 4 },\n\
    [⇒] : { a(0_t) },\n\
}\n";
    let (reading, roots, nodes) = completed(source, "object", 0);
    let object = node(&nodes, roots[0]);
    assert_eq!(object.dependencies.len(), 1);
    let candidate = node(&nodes, object.dependencies[0]);
    assert_eq!(candidate.stream, "a");
    assert_eq!(candidate.kind, DependencyKind::Fallback);
    assert!(matches!(candidate.reading, Reading::Gap { .. }));
    assert_eq!(candidate.fallback.as_ref().unwrap().key, "a");
    assert_eq!(candidate.fallback.as_ref().unwrap().entry.line, 6);

    let Reading::Value {
        value: Value::Block { entries },
        ..
    } = reading
    else {
        panic!("expected a block reading");
    };
    assert_eq!(entries.len(), 1);
    assert_eq!(entries[0].key, "a");
    assert_eq!(number(&entries[0].reading), "4");
    assert_eq!(reading_from(&entries[0].reading).unwrap().line, 5);
}

#[test]
fn conditional_scope_splits_do_not_return_a_partial_dependency_tree() {
    let model = Model::compile("x() {\n    [edge ⇒] : 1,\n}\n");
    assert!(model.diagnostics().is_empty(), "{:?}", model.diagnostics());
    let query = model.query("x").unwrap();
    assert!(matches!(
        query.upflow(&Coordinate::integer(1), Some(100)),
        Upflow::Conditional
    ));
}
