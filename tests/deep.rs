//! Long chains and deep nesting read on a small stack: memory bounds an expression's depth, not the
//! call stack (ROADMAP I.B). Each test runs on a thread of 1 MiB, the size of a Windows main thread.

use isn::api::{Reading, Request, Value, respond};

const STACK: usize = 1 << 20;
const N: usize = 100_000;

/// Reads `query` at 0 against `source` on a small stack. Returns a number's key, or else the
/// reading as text.
fn read(source: &str, query: String) -> String {
    let source = source.to_string();
    let run = move || {
        let req = Request {
            source,
            query: Some(query),
            at: Some("0".into()),
            budget: None,
            outline: false,
            ..Request::default()
        };
        let r = respond(&req);
        assert!(
            r.diagnostics.is_empty(),
            "{:?}",
            r.diagnostics.first().map(|d| &d.message)
        );
        match r.reading {
            Some(Reading::Value {
                value: Value::Number(n),
                ..
            }) => n.key,
            _ => r.display.unwrap(),
        }
    };
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(run)
        .unwrap()
        .join()
        .unwrap()
}

fn chain(first: &str, rest: &str, n: usize) -> String {
    format!("{first}{}", rest.repeat(n))
}

#[test]
fn a_long_sum_reads_left_to_right() {
    let sum = (0..N)
        .map(|i| i.to_string())
        .collect::<Vec<_>>()
        .join(" + ");
    assert_eq!(read("", sum), (N * (N - 1) / 2).to_string());
    assert_eq!(read("", chain("1", " - 1", N)), (1 - N as i64).to_string());
}

#[test]
fn a_long_product_reads_left_to_right() {
    assert_eq!(read("", chain("1", " * 2 / 2", N / 2)), "1");
    assert_eq!(read("", chain("1/2", " * 2", 40)), "549755813888");
}

#[test]
fn a_chain_keeps_the_grouping_written() {
    // Regrouping changes an approximate sum, so a chain is never rebalanced.
    assert_eq!(
        read("", "sqrt(0.01) + sqrt(0.04) + sqrt(0.09)".into()),
        "~0.6000000000000001"
    );
    assert_eq!(
        read("", "sqrt(0.01) + (sqrt(0.04) + sqrt(0.09))".into()),
        "~0.6"
    );
}

#[test]
fn an_error_inside_a_chain_names_what_was_read_so_far() {
    assert_eq!(
        read("", "1 + 2 - inf + inf + 5".into()),
        "error: `1 + 2 - inf + inf` has no meaning"
    );
    assert_eq!(
        read("", "1 + 2 * 3 / 0 * 4 + 5".into()),
        "error: `2 * 3 / 0` has no meaning"
    );
    let gap = "g() {\n    [1_t =>] : 1,\n}\n";
    assert_eq!(
        read(gap, format!("{} + g + 1", chain("1", " + 1", 10))),
        "error: `g` has no value here"
    );
}

#[test]
fn deep_parentheses_read() {
    assert_eq!(
        read("", format!("{}7{}", "(".repeat(N), ")".repeat(N))),
        "7"
    );
}

#[test]
fn deep_negation_and_powers_read() {
    assert_eq!(read("", format!("{}7", "- ".repeat(N))), "7");
    assert_eq!(read("", chain("1", "^1", N)), "1");
}

#[test]
fn deep_calls_read() {
    let id = "id(x) {\n    [=>] : x,\n}\n";
    assert_eq!(
        read(id, format!("{}3{}", "id(".repeat(N), ")".repeat(N))),
        "3"
    );
}

#[test]
fn a_deep_value_in_the_source_reads() {
    let src = format!(
        "t: 0\nf() {{\n    [=>] : {}t{} + {},\n}}\n",
        "(".repeat(N),
        ")".repeat(N),
        chain("1", " + 1", N)
    );
    assert_eq!(read(&src, "f".into()), (N + 1).to_string());
}
