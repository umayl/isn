//! Run with `cargo run --release --offline --example check_scaling -- [samples]`.
//!
//! This measures `check::never_winning_entries`, not the complete checker envisioned by
//! ROADMAP I.C. Its current implementation reparses the source, evaluates constant
//! endpoints, sorts them, and checks coverage with a persistent interval tree; it is not
//! the proposed general line sweep. Compilation and witness expansion are excluded.
//! Timings for these inputs are observations, not a proof of an asymptotic bound.

use isn::check::{NeverWinsProof, never_winning_entries};
use isn::desugar::{Program, compile};
use std::fmt::Write;
use std::hint::black_box;
use std::time::{Duration, Instant};

const SIZES: [usize; 6] = [256, 512, 1024, 2048, 4096, 8192];

#[derive(Clone, Copy)]
enum Case {
    Disjoint,
    Paired,
}

impl Case {
    fn name(self) -> &'static str {
        match self {
            Self::Disjoint => "disjoint",
            Self::Paired => "paired",
        }
    }

    fn source(self, n: usize) -> String {
        let mut source = String::from("s() {\n");
        for i in 0..n {
            let interval = match self {
                Self::Disjoint => i,
                Self::Paired => i / 2,
            };
            let lo = 3 * interval;
            writeln!(source, "[{lo}_t => {}_t]: 1,", lo + 1).unwrap();
        }
        source.push_str("}\n");
        source
    }

    fn validate(self, program: &Program, proofs: &[NeverWinsProof]) {
        let entries = &program.stream("s").expect("missing stream").entries;
        match self {
            Self::Disjoint => assert!(proofs.is_empty(), "disjoint entries must all win"),
            Self::Paired => {
                assert_eq!(proofs.len(), entries.len() / 2);
                for (proof, pair) in proofs.iter().zip(entries.as_chunks::<2>().0) {
                    assert_eq!(proof.entry, pair[0].span);
                    assert_eq!(proof.covered_by(), [pair[1].span]);
                }
            }
        }
    }
}

fn measure(case: Case, n: usize, samples: usize) {
    let source = case.source(n);
    let (program, diagnostics) = compile(&source);
    assert!(
        diagnostics.is_empty(),
        "invalid benchmark source: {diagnostics:?}"
    );
    assert_eq!(program.stream("s").unwrap().entries.len(), n);

    // Warm up and verify the actual proofs, including their witnesses, outside timing.
    case.validate(&program, &never_winning_entries(&program));
    let mut times = Vec::with_capacity(samples);
    for _ in 0..samples {
        let start = Instant::now();
        let proofs = black_box(never_winning_entries(black_box(&program)));
        let elapsed = start.elapsed();
        case.validate(&program, &proofs);
        times.push(elapsed);
    }
    times.sort_unstable();
    let median = if samples.is_multiple_of(2) {
        (times[samples / 2 - 1] + times[samples / 2]) / 2
    } else {
        times[samples / 2]
    };
    let ms = |d: Duration| d.as_secs_f64() * 1_000.0;
    println!(
        "{},{n},{},{:.3},{:.3},{:.3},{:.1}",
        case.name(),
        source.len(),
        ms(times[0]),
        ms(median),
        ms(times[samples - 1]),
        median.as_secs_f64() * 1e9 / (n as f64 * (n as f64).log2()),
    );
}

fn main() {
    let mut args = std::env::args().skip(1);
    let samples: usize = args
        .next()
        .map(|s| s.parse().expect("samples must be a positive integer"))
        .unwrap_or(5);
    assert!(samples > 0, "samples must be positive");
    assert!(
        args.next().is_none(),
        "expected at most one samples argument"
    );

    println!(
        "environment: {} / {}; debug assertions: {}; samples: {samples}",
        std::env::consts::OS,
        std::env::consts::ARCH,
        cfg!(debug_assertions)
    );
    println!(
        "one warm-up per case; source generation, compile, proof validation and result drop excluded"
    );
    println!("check includes reparsing, endpoint evaluation, sorting and interval-tree coverage");
    println!("case,entries,source_bytes,min_ms,median_ms,max_ms,median_ns_per_n_log2_n");
    for case in [Case::Disjoint, Case::Paired] {
        for n in SIZES {
            measure(case, n, samples);
        }
    }
    println!("Observed timings and normalization do not establish O(n log n).");
}
