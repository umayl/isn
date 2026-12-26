//! Reproducible read-throughput probe: `cargo run --release --offline --example read_throughput`.
//! The memo table belongs to one reader, so repeated `Query::read` calls are cold across reads;
//! `b + b` exercises only the cache hit from its second `b` call within one read.

use isn::api::{Coordinate, Execution, Model, Query};
use std::hint::black_box;
use std::time::Instant;

fn cached_flags(query: &Query, at: &Coordinate) -> Vec<bool> {
    match query.execution(at, None) {
        Execution::Complete { calls } => calls
            .iter()
            .filter(|call| call.stream == "b")
            .map(|call| call.cached)
            .collect(),
        other => panic!("expected a complete execution, got {other:?}"),
    }
}

fn measure(label: &str, query: &Query, at: &Coordinate, iterations: u64) {
    let start = Instant::now();
    for _ in 0..iterations {
        black_box(query.read(at, None));
    }
    let elapsed = start.elapsed();
    let seconds = elapsed.as_secs_f64();
    println!(
        "{label}: {iterations} reads, {:.3} ms total, {:.1} ns/read, {:.0} reads/s",
        elapsed.as_secs_f64() * 1_000.0,
        seconds * 1_000_000_000.0 / iterations as f64,
        iterations as f64 / seconds,
    );
}

fn main() {
    let iterations = std::env::args()
        .nth(1)
        .map(|n| n.parse().expect("iteration count must be an integer"))
        .unwrap_or(100_000_u64);
    assert!(iterations > 0, "iteration count must be positive");

    let model = Model::compile("a: 2\nb: a + 1\n");
    assert!(
        model.diagnostics().is_empty(),
        "benchmark source did not compile"
    );
    let cold = model.query("b").expect("cold query should parse");
    let memoized = model.query("b + b").expect("memoized query should parse");
    let at = Coordinate::integer(0);

    let cold_flags = cached_flags(&cold, &at);
    let first_memoized_flags = cached_flags(&memoized, &at);
    let second_memoized_flags = cached_flags(&memoized, &at);
    assert_eq!(cold_flags, [false]);
    assert_eq!(first_memoized_flags, [false, true]);
    assert_eq!(second_memoized_flags, [false, true]);

    println!(
        "environment: {} / {}",
        std::env::consts::OS,
        std::env::consts::ARCH
    );
    println!("iterations per case: {iterations}; source/query setup excluded");
    println!(
        "execution cache flags for b: cold={cold_flags:?}, same-query executions={first_memoized_flags:?} then {second_memoized_flags:?}"
    );
    println!("memoized case records one intra-read hit; each read starts with a cold memo table.");

    measure("cold (b)", &cold, &at, iterations);
    measure(
        "repeated same-query reads with intra-read hit (b + b)",
        &memoized,
        &at,
        iterations,
    );
}
