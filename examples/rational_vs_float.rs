//! Same ISN model, with the compared value passed as an explicit anchor input.
//! Run: `cargo run --release --offline --example rational_vs_float -- 10000 3`.
//!
//! Each query explicitly passes its anchor to `sample(anchor_t)`. Approximate anchors are
//! seeded by `sqrt` in the query and that native evaluation is included in each timed read.
//! Arithmetic with an approximate operand uses f64; literals remain exact until combined
//! with it. This measures complete API reads and output conversion, not bare arithmetic.

#[path = "support/rational_vs_float.rs"]
mod fixture;

use isn::api::{Coordinate, Query};
use std::hint::black_box;
use std::time::Instant;

fn measure(cases: &[fixture::Case], approximate: bool, iterations: u64) -> f64 {
    let start = Instant::now();
    for _ in 0..iterations {
        for case in cases {
            let (query, coordinate): (&Query, &Coordinate) = if approximate {
                (&case.approximate_query, &case.approximate_coordinate)
            } else {
                (&case.exact_query, &case.exact_coordinate)
            };
            black_box(query.read(black_box(coordinate), None));
        }
    }
    start.elapsed().as_secs_f64()
}

fn main() {
    let mut args = std::env::args().skip(1);
    let iterations: u64 = args
        .next()
        .map(|s| s.parse().expect("invalid iterations"))
        .unwrap_or(10_000);
    let rounds: u64 = args
        .next()
        .map(|s| s.parse().expect("invalid rounds"))
        .unwrap_or(3);
    assert!(
        iterations > 0 && rounds > 0 && args.next().is_none(),
        "usage: rational_vs_float [positive iterations] [positive rounds]"
    );

    let cases = fixture::setup();
    println!(
        "environment: {} / {}",
        std::env::consts::OS,
        std::env::consts::ARCH
    );
    println!("source: {}", fixture::SOURCE);
    println!("explicit anchor calls: sample((numerator/denominator)_t) and sample((sqrt-seed)_t)");
    println!(
        "anchors: -1, 1/2, 1, 2; {iterations} reads/anchor; {} reads/mode/round; {rounds} rounds",
        iterations * cases.len() as u64
    );
    println!(
        "query setup and exact coordinate construction excluded; approximate sqrt seeding is included in each approximate read"
    );
    println!(
        "full reads and output conversion included; timings are end-to-end, not bare arithmetic"
    );

    for case in &cases {
        let e = fixture::number(case.exact_query.read(&case.exact_coordinate, None));
        let a = fixture::number(
            case.approximate_query
                .read(&case.approximate_coordinate, None),
        );
        assert!(
            case.exact_coordinate.number().exact && !case.approximate_coordinate.number().exact
        );
        assert_eq!(
            case.exact_coordinate.number().float,
            case.approximate_coordinate.number().float
        );
        assert!(e.exact && !a.exact);
        assert_eq!(e.key, case.expected);
        println!(
            "at {} / {}: exact={} float={:.17} approximate={:.17}",
            case.exact_coordinate.number().key,
            case.seed,
            e.key,
            e.float,
            a.float
        );
    }

    for round in 0..rounds {
        // Alternate order rather than selecting whichever result is fastest.
        for approximate in if round % 2 == 0 {
            [false, true]
        } else {
            [true, false]
        } {
            let seconds = measure(&cases, approximate, iterations);
            let reads = iterations as f64 * cases.len() as f64;
            println!(
                "round {} {}: {:.3} ms, {:.1} ns/read",
                round + 1,
                if approximate { "approximate" } else { "exact" },
                seconds * 1_000.0,
                seconds * 1_000_000_000.0 / reads
            );
        }
    }
}
