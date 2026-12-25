//! ROADMAP I.H, harder demonstrations: README VIII.I's two counters run on a machine that halts
//! and on one that does not, a Collatz probe, and NASA FRET's finite-state-machine case study.
//!
//! These tests use only `isn::api`, and assert only readings and outcomes the README specifies.
//! Every horizon, budget and trace length below is an argument of the test, written next to
//! the reason it has that value. A bounded check shows what it checks up to its bound and
//! nothing beyond it.

use isn::api::{Coordinate, Model, Query, Reading, Request, Severity, Value, respond};
use std::time::Instant;

fn compile(source: &str) -> Model {
    let model = Model::compile(source);
    let errors: Vec<_> = model.diagnostics().iter().filter(|d| d.severity == Severity::Error).collect();
    assert!(errors.is_empty(), "{errors:#?}");
    model
}

fn query(model: &Model, text: &str) -> Query {
    model.query(text).unwrap_or_else(|d| panic!("{text}: {d:#?}"))
}

fn key(reading: &Reading) -> Option<&str> {
    match reading {
        Reading::Value { value: Value::Number(n), .. } => Some(&n.key),
        _ => None,
    }
}

fn whole(m: u64) -> Coordinate {
    Coordinate::integer(m as i64)
}

fn gap(reading: &Reading, stream: &str) -> bool {
    matches!(reading, Reading::Gap { stream: s, .. } if s == stream)
}

// ---------------------------------------------------------------------------------------------
// 1. Two counters (README VIII.I)
// ---------------------------------------------------------------------------------------------

/// The `isn` block of README VIII.I, which each two-counter example must contain verbatim.
fn readme_two_counters() -> String {
    let readme = include_str!("../README.md").replace('\r', "");
    let section = &readme[readme.find("### VIII.I. Two counters").expect("README has VIII.I")..];
    let open = section.find("```isn\n").expect("VIII.I has an isn block") + "```isn\n".len();
    let close = open + section[open..].find("```").expect("the block closes");
    section[open..close].to_string()
}

#[derive(Clone, Copy)]
enum Ins {
    /// INC(r, j)
    Inc(usize, usize),
    /// JZDEC(r, j, k)
    Jzdec(usize, usize, usize),
    Halt,
}

/// The machine's instruction and counters after each of `steps` steps, as README VIII.I
/// defines them; instructions are numbered from 1, and HALT holds the machine where it is.
fn simulate(program: &[Ins], steps: usize) -> Vec<(usize, [u64; 2])> {
    let mut state = (1, [0, 0]);
    let mut trace = vec![state];
    for _ in 0..steps {
        let (i, mut c) = state;
        let next = match program[i - 1] {
            Ins::Inc(r, j) => {
                c[r] += 1;
                j
            }
            Ins::Jzdec(r, j, _) if c[r] == 0 => j,
            Ins::Jzdec(r, _, k) => {
                c[r] -= 1;
                k
            }
            Ins::Halt => i,
        };
        state = (next, c);
        trace.push(state);
    }
    trace
}

const A: usize = 0;
const B: usize = 1;

/// examples/two_counters_halts.isn: A := 3, then move A into B; halts after 10 steps.
const HALTS: [Ins; 6] = [Ins::Inc(A, 2), Ins::Inc(A, 3), Ins::Inc(A, 4), Ins::Jzdec(A, 6, 5), Ins::Inc(B, 4), Ins::Halt];

/// examples/two_counters_runs.isn: adds 1 to A and B on every pass and never halts.
const RUNS: [Ins; 5] = [Ins::Inc(A, 2), Ins::Inc(A, 3), Ins::Jzdec(A, 5, 4), Ins::Inc(B, 1), Ins::Halt];

/// Reads q, a, b and probe at `coordinates` and checks them against the simulation:
/// q and the counters at ⌊c⌋, and probe 0 before the halt and no value from it on.
fn check_machine(model: &Model, program: &[Ins], coordinates: &[(Coordinate, usize)], budget: Option<u64>) {
    let last = coordinates.iter().map(|&(_, m)| m).max().unwrap_or(0);
    let sim = simulate(program, last);
    let h = program.len();
    let at: Vec<Coordinate> = coordinates.iter().map(|(c, _)| c.clone()).collect();
    let q = query(model, "q").read_many(&at, budget);
    let a = query(model, "a").read_many(&at, budget);
    let b = query(model, "b").read_many(&at, budget);
    let probe = query(model, "probe").read_many(&at, budget);
    let halted = query(model, "halted").read_many(&at, budget);
    for (n, &(ref c, m)) in coordinates.iter().enumerate() {
        let (i, [ca, cb]) = sim[m];
        let at = c.number().display;
        assert_eq!(key(&q[n]), Some(i.to_string().as_str()), "q at {at}: {:?}", q[n]);
        assert_eq!(key(&a[n]), Some(ca.to_string().as_str()), "a at {at}: {:?}", a[n]);
        assert_eq!(key(&b[n]), Some(cb.to_string().as_str()), "b at {at}: {:?}", b[n]);
        if i == h {
            assert!(gap(&probe[n], "gap_at_h"), "probe at {at}: {:?}", probe[n]);
            assert_eq!(key(&halted[n]), Some("1"), "halted at {at}: {:?}", halted[n]);
        } else {
            assert_eq!(key(&probe[n]), Some("0"), "probe at {at}: {:?}", probe[n]);
            assert_eq!(key(&halted[n]), Some("0"), "halted at {at}: {:?}", halted[n]);
        }
    }
}

/// The budget for `halt_step`, a test argument, and the same for both machines. It must let the
/// halting machine's search reach step 10, which the test asserts; when this was written that
/// search needed 178 stream reads from step 0, so this budget leaves a margin of over 50 times.
/// On the machine that runs, the same budget ends the search unfinished. That is not a claim
/// about the machine: any budget ends that search unfinished, and no budget proves that a
/// machine runs forever. The value is otherwise chosen for cost (about a second per read in a
/// debug build).
const HALT_SEARCH_BUDGET: u64 = 10_000;

#[test]
fn two_counters_halting_machine() {
    let source = include_str!("../examples/two_counters_halts.isn");
    assert!(source.replace('\r', "").contains(&readme_two_counters()), "not README VIII.I verbatim");
    let model = compile(source);

    // The machine halts at step 10, holding A = 0 and B = 3.
    let sim = simulate(&HALTS, 10);
    assert_eq!(sim[9], (4, [0, 3]));
    assert_eq!(sim[10], (6, [0, 3]));

    // Every whole step from 0 to 12, and every half step between them, where q(t) = q(⌊t⌋).
    let mut coordinates: Vec<(Coordinate, usize)> = (0..=12).map(|m| (whole(m), m as usize)).collect();
    coordinates.extend((0..12).map(|m| (Coordinate::ratio(2 * m + 1, 2).unwrap(), m as usize)));
    check_machine(&model, &HALTS, &coordinates, None);

    let at10 = query(&model, "probe").read(&whole(10), None);
    assert_eq!(at10, Reading::Gap { stream: "gap_at_h".into(), at: "6".into() });

    let halt_step = query(&model, "halt_step");
    assert_eq!(key(&halt_step.read(&whole(0), Some(HALT_SEARCH_BUDGET))), Some("10"));
    assert_eq!(key(&halt_step.read(&whole(12), Some(HALT_SEARCH_BUDGET))), Some("12"));
}

/// The horizon for the machine that runs, a test argument: q, the counters and probe are read
/// at every whole step from 0 to it. It covers 25 full passes of instructions 1 to 4, so every
/// instruction and both branches' conditions are read many times over. A reader memoises
/// within one read only, so the read at step m costs O(m) and the check O(horizon²); the value
/// is chosen for cost, to keep the test to seconds in a debug build. Nothing is claimed beyond
/// it: that this machine never halts is the argument in examples/two_counters_runs.isn, not
/// something a bounded run can show.
const RUNS_HORIZON: u64 = 100;

#[test]
fn two_counters_machine_that_runs() {
    let source = include_str!("../examples/two_counters_runs.isn");
    assert!(source.replace('\r', "").contains(&readme_two_counters()), "not README VIII.I verbatim");
    let model = compile(source);

    // After 4k steps the machine is at instruction 1 with A = B = k.
    let sim = simulate(&RUNS, 8);
    assert_eq!((sim[4], sim[8]), ((1, [1, 1]), (1, [2, 2])));

    // Not halted at any whole step up to the horizon; the readings match the simulation.
    let start = Instant::now();
    let coordinates: Vec<(Coordinate, usize)> = (0..=RUNS_HORIZON).map(|m| (whole(m), m as usize)).collect();
    check_machine(&model, &RUNS, &coordinates, None);
    eprintln!("two counters, runs: horizon {RUNS_HORIZON} read in {:.2?}", start.elapsed());

    // The search for a halting step ends unfinished under the test's budget.
    let start = Instant::now();
    let reading = query(&model, "halt_step").read(&whole(0), Some(HALT_SEARCH_BUDGET));
    assert!(matches!(reading, Reading::Unfinished { .. }), "{reading:?}");
    eprintln!("two counters, runs: halt_step at 0 with budget {HALT_SEARCH_BUDGET}: {reading:?} in {:.2?}", start.elapsed());

    let response = respond(&Request {
        source: source.into(),
        query: Some("halt_step".into()),
        at: Some("0".into()),
        budget: Some(HALT_SEARCH_BUDGET),
        outline: false,
    });
    let display = response.display.unwrap_or_default();
    assert!(display.starts_with("unfinished after "), "{display}");
}

// ---------------------------------------------------------------------------------------------
// 2. Collatz (README VIII.I, last paragraph)
// ---------------------------------------------------------------------------------------------

/// The number of steps from `n` to 1, and the largest iterate on the way, computed in Rust;
/// `None` on overflow.
fn collatz_steps(mut n: u64) -> Option<(u64, u64)> {
    let (mut steps, mut peak) = (0, n);
    while n != 1 {
        n = if n % 2 == 0 { n / 2 } else { n.checked_mul(3)?.checked_add(1)? };
        steps += 1;
        peak = peak.max(n);
    }
    Some((steps, peak))
}

/// The horizon, a test argument: every start from 1 to it is checked. The value is chosen for
/// cost, to keep the test to seconds in a debug build; it has no other basis. It also keeps
/// every iterate (the largest, from 703, is 250504) far below 2³², the largest exponent for
/// which `^` is exact in the reference reader today, which `odd` relies on; every reading is
/// compared with an exact whole number. Every start beyond the horizon is unchecked here.
const COLLATZ_HORIZON: u64 = 1000;

/// The budget per read, a test argument and only a guard against a hang: every read below is
/// expected to finish, and the test fails if one does not.
const COLLATZ_BUDGET: u64 = 10_000_000;

#[test]
fn collatz_every_start_up_to_the_horizon_reaches_one() {
    let model = compile(include_str!("../examples/collatz.isn"));
    let start = Instant::now();
    let starts: Vec<u64> = (1..=COLLATZ_HORIZON).collect();
    let (expected, peaks): (Vec<u64>, Vec<u64>) = starts.iter().map(|&n| collatz_steps(n).expect("no overflow")).unzip();
    let peak = peaks.iter().max().copied().unwrap_or(0);
    assert!(peak < 1 << 32, "an iterate reaches {peak}, where `^` in `odd` is not known to be exact");
    let at: Vec<Coordinate> = starts.iter().map(|&n| whole(n)).collect();
    let readings = query(&model, "steps").read_many(&at, Some(COLLATZ_BUDGET));
    for ((n, s), r) in starts.iter().zip(&expected).zip(&readings) {
        assert_eq!(key(r), Some(s.to_string().as_str()), "steps at {n}: {r:?}");
    }
    eprintln!("collatz: steps read for 1..={COLLATZ_HORIZON} in {:.2?}", start.elapsed());

    // The probe of README VIII.I reads 0 one step before the orbit first reaches 1, and no value
    // at that step.
    let start = Instant::now();
    let cases: Vec<(u64, u64)> = starts.iter().copied().zip(expected.iter().copied()).collect();
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
    std::thread::scope(|scope| {
        for chunk in cases.chunks(cases.len().div_ceil(threads)) {
            let model = &model;
            scope.spawn(move || {
                for &(n, s) in chunk {
                    let probe = query(model, &format!("probe({n})"));
                    let at_s = probe.read(&whole(s), Some(COLLATZ_BUDGET));
                    assert!(gap(&at_s, "above_one"), "probe({n}) at {s}: {at_s:?}");
                    if s > 0 {
                        let before = probe.read(&whole(s - 1), Some(COLLATZ_BUDGET));
                        assert_eq!(key(&before), Some("0"), "probe({n}) at {}: {before:?}", s - 1);
                    }
                }
            });
        }
    });
    let (n, s) = cases.iter().max_by_key(|&(_, s)| *s).unwrap();
    eprintln!("collatz: probe read for 1..={COLLATZ_HORIZON} in {:.2?}; longest: {n} in {s} steps, peak {peak}", start.elapsed());
}
