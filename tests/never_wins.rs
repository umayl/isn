use isn::api::{Coordinate, Model, Reading, Value};
use isn::check::never_winning_entries;
use isn::desugar::compile;

fn proofs(source: &str) -> Vec<(String, Vec<String>)> {
    let (program, _) = compile(source);
    never_winning_entries(&program)
        .iter()
        .map(|p| {
            (
                program.text(p.entry).to_owned(),
                p.covered_by()
                    .iter()
                    .map(|&s| program.text(s).to_owned())
                    .collect(),
            )
        })
        .collect()
}

#[test]
fn closed_ranges_points_and_undefined_are_proven_by_later_plain_entries() {
    let source =
        "s() { [0_t => 10_t]: 1, [0_t => 10_t]: undefined, [20_t]: 3, [20_t => 21_t]: 4 }\n";
    let p = proofs(source);
    assert_eq!(p.len(), 2);
    assert_eq!(
        p[0],
        (
            "[0_t => 10_t]: 1".into(),
            vec!["[0_t => 10_t]: undefined".into()]
        )
    );
    assert_eq!(p[1], ("[20_t]: 3".into(), vec!["[20_t => 21_t]: 4".into()]));
}

#[test]
fn catcher_and_normal_ranges_are_separate_and_unknown_bounds_are_not_guessed() {
    let source = "s() { [undefined_t]: 1, [undefined_t]: undefined, [0_t]: 2, [undefined_t => undefined_t]: 3 }\n";
    let p = proofs(source);
    assert_eq!(p.len(), 1);
    assert!(p[0].0.starts_with("[undefined_t]: 1"));
    assert!(proofs("s(a_t) { [0_t => a_t]: 1, [0_t => 10_t]: 2 }\n").is_empty());
    assert!(proofs("s() { [0_t => 10_t]: 1, [0_t => 9_t]: 2 }\n").is_empty());
    assert!(proofs("s() { [0_t => 10_t]: 1, [0_t => 1/0_t]: 2 }\n").is_empty());
}

#[test]
fn unions_require_no_hole_and_retain_each_witness() {
    let source = "s() { [0_t => 10_t]: 1, [5_t => 10_t]: 2, [0_t => 5_t]: 3 }\n";
    let p = proofs(source);
    assert_eq!(p.len(), 1);
    assert_eq!(p[0].1, vec!["[5_t => 10_t]: 2", "[0_t => 5_t]: 3"]);
    assert!(proofs("s() { [0_t => 10_t]: 1, [0_t => 4_t]: 2, [5_t => 10_t]: 3 }\n").is_empty());
    assert!(proofs("s() { [0_t => 1_t]: 1, [0_t]: 2, [1_t]: 3 }\n").is_empty());
}

#[test]
fn infinite_and_exact_arithmetic_endpoints_are_inclusive() {
    let source = "s() { [-inf_t => inf_t]: 1, [-inf_t => 1/2_t]: 2, [1/2_t => inf_t]: 3 }\n";
    let p = proofs(source);
    assert_eq!(p.len(), 1);
    let model = Model::compile(source);
    let query = model.query("s").unwrap();
    for at in [
        Coordinate::approx(f64::NEG_INFINITY).unwrap(),
        Coordinate::ratio(1, 2).unwrap(),
        Coordinate::approx(f64::INFINITY).unwrap(),
    ] {
        assert!(
            !matches!(query.read(&at, None), Reading::Value { value: Value::Number(ref n), .. } if n.key == "1")
        );
    }
}

#[test]
fn undefined_is_a_winner_but_gap_in_a_child_allows_fallback() {
    let source = "s() { [=>]: 1, [=>]: undefined }\n";
    assert_eq!(proofs(source).len(), 1);
    let model = Model::compile(source);
    assert!(matches!(
        model
            .query("s")
            .unwrap()
            .read(&Coordinate::integer(0), None),
        Reading::Undefined { .. }
    ));
    let source = "g() { [0_t]: 1 }\ns() { [=>]: { g: 7 }, [=>]: { g(1_t) } }\n";
    assert!(proofs(source).is_empty());
    let model = Model::compile(source);
    match model
        .query("s")
        .unwrap()
        .read(&Coordinate::integer(0), None)
    {
        Reading::Value {
            value: Value::Block { entries },
            ..
        } => {
            assert!(
                matches!(&entries[0].reading, Reading::Value { value: Value::Number(n), .. } if n.key == "7")
            );
        }
        other => panic!("expected block, got {other:?}"),
    }
}

#[test]
fn per_key_fallback_and_same_coordinate_self_reads_are_not_dimmed() {
    assert!(proofs("s() { [=>]: { a: 1, b: 2 }, [=>]: { a: 3 } }\n").is_empty());
    assert!(proofs("s() { [=>]: 1, [=>]: s }\n").is_empty());
    assert!(proofs("s(x) { [=>]: 1, [=>]: x }\n").is_empty());
    assert!(proofs("s() { [=>]: 1, [=>]: { f(0) } }\n").is_empty());
}

#[test]
fn a_plain_outer_override_covers_a_nested_block_even_when_clipped() {
    let source = "s() { [0_t => 10_t]: { a: { x: 1 }, b: 2 }, [0_t => 10_t]: 9 }\np() { [2_t => 3_t]: { inner: s } }\n";
    let p = proofs(source);
    assert_eq!(p.len(), 1);
    assert!(p[0].0.contains("{ a: { x: 1 }, b: 2 }"));
    let model = Model::compile(source);
    let result = model
        .query("p")
        .unwrap()
        .read(&Coordinate::integer(2), None);
    assert!(matches!(
        result,
        Reading::Value {
            value: Value::Block { .. },
            ..
        }
    ));
}

#[test]
fn proven_integer_intervals_never_supply_a_sampled_reading() {
    for lo in -2..=2 {
        for hi in lo..=2 {
            for outer_lo in -2..=2 {
                for outer_hi in outer_lo..=2 {
                    let source = format!(
                        "s() {{ [{lo}_t => {hi}_t]: 101, [{outer_lo}_t => {outer_hi}_t]: 202 }}\n"
                    );
                    let p = proofs(&source);
                    assert_eq!(!p.is_empty(), outer_lo <= lo && hi <= outer_hi, "{source}");
                    if !p.is_empty() {
                        let model = Model::compile(&source);
                        let query = model.query("s").unwrap();
                        for at in -3..=3 {
                            assert!(
                                !matches!(query.read(&Coordinate::integer(at), None), Reading::Value { value: Value::Number(ref n), .. } if n.key == "101"),
                                "{source} at {at}"
                            );
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn unions_match_an_independent_half_step_oracle() {
    let intervals: Vec<_> = (-2..=2)
        .flat_map(|lo| (lo..=2).map(move |hi| (lo, hi)))
        .collect();
    for &(lo, hi) in &intervals {
        for &(a, b) in &intervals {
            for &(c, d) in &intervals {
                let source = format!(
                    "s() {{ [{lo}_t => {hi}_t]: 101, [{a}_t => {b}_t]: 202, [{c}_t => {d}_t]: 303 }}\n"
                );
                let first = format!("[{lo}_t => {hi}_t]: 101");
                let proved = proofs(&source).iter().any(|(entry, _)| entry == &first);
                let covered = (2 * lo..=2 * hi)
                    .all(|x| (2 * a <= x && x <= 2 * b) || (2 * c <= x && x <= 2 * d));
                assert_eq!(proved, covered, "{source}");
                if proved {
                    let model = Model::compile(&source);
                    let query = model.query("s").unwrap();
                    for x in 2 * lo..=2 * hi {
                        assert!(
                            !matches!(query.read(&Coordinate::ratio(x, 2).unwrap(), None), Reading::Value { value: Value::Number(ref n), .. } if n.key == "101"),
                            "{source} at {x}/2"
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn parse_recovery_is_inconclusive_and_large_streams_are_checked() {
    assert!(proofs("s() { [=>]: 1, [=>]: 2 }\nbad ?\n").is_empty());
    let entries = vec!["[=>]: 1"; 4096].join(", ");
    assert_eq!(proofs(&format!("s() {{ {entries} }}")).len(), 4095);
}

#[test]
fn large_fragmented_unions_share_witness_snapshots() {
    let n = 1100;
    let mut source = String::from("s() { ");
    for _ in 0..n {
        source.push_str(&format!("[0_t => {n}_t]: 0, "));
    }
    for i in 0..n {
        source.push_str(&format!("[{i}_t => {}_t]: 1, ", i + 1));
    }
    source.push('}');
    let (program, diagnostics) = compile(&source);
    assert!(diagnostics.is_empty());
    let result = never_winning_entries(&program);
    assert_eq!(result.len(), n);
    let witnesses = result[0].covered_by();
    assert_eq!(witnesses.len(), n);
    assert!(
        witnesses
            .iter()
            .all(|span| span.start > result[0].entry.end)
    );
}
