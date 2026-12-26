//! ROADMAP I.H, harder demonstrations: two counters run on a machine that halts
//! and on one that does not, a Collatz probe, and NASA FRET's finite-state-machine case study.
//!
//! These tests use only `isn::api`, and assert only readings and outcomes the README specifies.
//! Every horizon, budget and trace length below is an argument of the test, written next to
//! the reason it has that value. A bounded check shows what it checks up to its bound and
//! nothing beyond it.

use isn::api::{Coordinate, Model, Query, Reading, Request, Severity, Value, respond};
use std::collections::HashMap;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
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
    let section = &readme[readme.find("### VIII.I. Two counters")
        .expect("README is missing ### VIII.I. Two counters and its shared ISN block")..];
    let open = section.find("```isn\n").expect("VIII.I has an isn block") + "```isn\n".len();
    let close = open + section[open..].find("```").expect("the block closes");
    section[open..close].to_string()
}

#[test]
fn two_counters_readme_example_is_verbatim() {
    let block = readme_two_counters();
    for source in [
        include_str!("../examples/two_counters_halts.isn"),
        include_str!("../examples/two_counters_runs.isn"),
    ] {
        assert!(source.replace('\r', "").contains(&block), "not README VIII.I verbatim");
    }
}

#[derive(Clone, Copy)]
enum Ins {
    /// INC(r, j)
    Inc(usize, usize),
    /// JZDEC(r, j, k)
    Jzdec(usize, usize, usize),
    Halt,
}

/// The machine's instruction and counters after each of `steps` steps; instructions are
/// numbered from 1, and HALT holds the machine where it is.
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

#[test]
fn two_counters_shifted_anchors_and_ordinary_t() {
    for (source, program) in [
        (include_str!("../examples/two_counters_halts.isn"), &HALTS[..]),
        (include_str!("../examples/two_counters_runs.isn"), &RUNS[..]),
    ] {
        let model = compile(&format!("{source}\nt: 97\n"));
        let coordinates = [(whole(0), 0), (whole(4), 4), (whole(10), 10)];
        check_machine(&model, program, &coordinates, None);
        if program.len() == HALTS.len() {
            let reading = query(&model, "halt_step").read(&whole(0), Some(HALT_SEARCH_BUDGET));
            assert_eq!(key(&reading), Some("10"), "bound t: {reading:?}");
        }

        // An anchor one step later is one step behind, and vice versa,
        // including between whole coordinates.
        let sim = simulate(program, 6);
        for (coordinate, behind, ahead) in [
            (whole(4), 3, 5),
            (Coordinate::ratio(9, 2).unwrap(), 3, 5),
        ] {
            for (stream, index) in [("state_q", 0), ("state_a", 1), ("state_b", 2)] {
                for (anchor, step) in [("1", behind), ("-1", ahead)] {
                    let (q, [a, b]) = sim[step];
                    let expected = [q as u64, a, b][index].to_string();
                    let reading = query(&model, &format!("{stream}({anchor}ₜ)")).read(&coordinate, None);
                    assert_eq!(key(&reading), Some(expected.as_str()), "{stream}({anchor}ₜ): {reading:?}");
                }
            }
        }
    }
}

/// The budget for `halt_step`, a test argument, and the same for both machines. It must let the
/// halting machine's search reach step 10, which the test asserts.
/// On the machine that runs, the same budget ends the search unfinished. That is not a claim
/// about the machine: any budget ends that search unfinished, and no budget proves that a
/// machine runs forever. The value is otherwise chosen for cost (about a second per read in a
/// debug build).
const HALT_SEARCH_BUDGET: u64 = 10_000;

#[test]
fn two_counters_halting_machine() {
    let source = include_str!("../examples/two_counters_halts.isn");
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
    for start in [0, 1, 9, 10, 11, 12] {
        let expected = start.max(10).to_string();
        let reading = halt_step.read(&whole(start), Some(HALT_SEARCH_BUDGET));
        assert_eq!(key(&reading), Some(expected.as_str()), "halt_step at {start}: {reading:?}");
    }
    for (start, expected) in [(19, "21/2"), (21, "21/2")] {
        let coordinate = Coordinate::ratio(start, 2).unwrap();
        let reading = query(&model, &format!("halt_step_from(({start}/2)ₜ)"))
            .read(&coordinate, Some(HALT_SEARCH_BUDGET));
        assert_eq!(key(&reading), Some(expected), "halt_step_from at {start}/2: {reading:?}");
    }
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
    let reading = query(&model, "halt_step_from((1/2)ₜ)")
        .read(&Coordinate::ratio(1, 2).unwrap(), Some(HALT_SEARCH_BUDGET));
    assert!(matches!(reading, Reading::Unfinished { .. }), "{reading:?}");

    let response = respond(&Request {
        source: source.into(),
        query: Some("halt_step".into()),
        at: Some("0".into()),
        budget: Some(HALT_SEARCH_BUDGET),
        outline: false,
        ..Request::default()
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
        n = if n.is_multiple_of(2) { n / 2 } else { n.checked_mul(3)?.checked_add(1)? };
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

    // Beyond the horizon the result is *unproven* (README VII.F), with the range checked. The
    // reader has no ever / never query yet, so that report is this test's own. What the reader
    // does show is that a read cut short by its budget is unfinished, never a start that does
    // not reach 1: steps at 27 recurses 111 times, so a budget of 1 cannot finish it.
    assert_eq!(expected[26], 111);
    let short = query(&model, "steps").read(&whole(27), Some(1));
    assert!(matches!(short, Reading::Unfinished { .. }), "steps at 27 with budget 1: {short:?}");
    eprintln!("collatz: every start in 1..={COLLATZ_HORIZON} reaches 1; unproven beyond {COLLATZ_HORIZON}");
}

// ---------------------------------------------------------------------------------------------
// 3. NASA FRET's finite-state machine requirements, as README V.H monitors
// ---------------------------------------------------------------------------------------------
//
// examples/fret_fsm.isn writes each requirement of FRET's finite-state machine case study as a
// monitor: a condition stream, and a timing pattern applied to it, which reads 1 wherever the
// requirement is broken. The tests below compare those monitors with FRET's own formalisation,
// the past-time formula FRET generates for each requirement, on exhaustive traces. FRET's
// formula is `H ψ`. Where ψ reads true at a position the monitor must read 0, and where false,
// 1; and `H ψ` must read true exactly while the monitor has read 0 at every tick so far. Three
// checks:
//
// - conditions: every requirement's condition stream against FRET's condition, on every
//   letter (one value for each of the requirement's variables). Each condition stream reads
//   every input at its own tick only, as its text shows, so one tick is all it can see;
// - timings: every requirement's timing pattern against FRET's formula with the condition
//   replaced by a single proposition, on every sequence of its values up to a length derived
//   below; together with the first check, this covers every trace of every length;
// - end to end: every monitor against FRET's formula, unchanged, on every trace up to a short
//   length chosen for cost.

/// FRET's formalisation of the requirements of its finite-state machine case study: each
/// requirement's id, its condition (`post_condition_SMV_pt`), and the past-time formula FRET
/// generates for the whole requirement (`ptExpanded`), quoted unchanged from
/// <https://github.com/NASA-SW-VnV/fret/blob/cf0f913cc15c41705e803593297e89cd6056b839/caseStudies/FiniteStateMachine/fsm_reqts_and_vars.json>.
///
/// FRET, Formal Requirements Elicitation Tool. Copyright © 2025, United States Government, as
/// represented by the Administrator of the National Aeronautics and Space Administration. All
/// rights reserved. Licensed under the Apache License, Version 2.0
/// (<http://www.apache.org/licenses/LICENSE-2.0>); see LICENSE.pdf at the same commit.
const FRET_FSM: [(&str, &str, &str); 13] = [
    ("FSM-001", "((((limits & (! standby)) & (! apfail)) & supported) -> pullup)", "(H ((((limits & (! standby)) & (! apfail)) & supported) -> pullup))"),
    ("FSM-002", "((standby & (state = ap_transition_state)) -> (STATE = ap_standby_state))", "(H ((standby & (state = ap_transition_state)) -> (STATE = ap_standby_state)))"),
    ("FSM-003", "((((state = ap_transition_state) & good) & supported) -> (STATE = ap_nominal_state))", "(H ((((state = ap_transition_state) & good) & supported) -> (STATE = ap_nominal_state)))"),
    ("FSM-004", "(((! good) & (state = ap_nominal_state)) -> (STATE = ap_maneuver_state))", "(H (((! good) & (state = ap_nominal_state)) -> (STATE = ap_maneuver_state)))"),
    ("FSM-005", "(((state = ap_nominal_state) & standby) -> (STATE = ap_standby_state))", "(H (((state = ap_nominal_state) & standby) -> (STATE = ap_standby_state)))"),
    ("FSM-006", "((((state = ap_maneuver_state) & standby) & good) -> (STATE = ap_standby_state))", "(H ((O[0,5] (! (Y TRUE))) -> ((((state = ap_maneuver_state) & standby) & good) -> (STATE = ap_standby_state))))"),
    ("FSM-007", "((((state = ap_maneuver_state) & supported) & good) -> (STATE = ap_transition_state))", "(H ((H (! ((((state = ap_maneuver_state) & supported) & good) -> (STATE = ap_transition_state)))) -> (O[0,4] (! (Y TRUE)))))"),
    ("FSM-008", "(((state = ap_standby_state) & (! standby)) -> (STATE = ap_transition_state))", "(H (((state = ap_standby_state) & (! standby)) -> (STATE = ap_transition_state)))"),
    ("FSM-009", "(((state = ap_standby_state) & apfail) -> (STATE = ap_maneuver_state))", "(H (((state = ap_standby_state) & apfail) -> (STATE = ap_maneuver_state)))"),
    ("FSM-010", "(((senstate = sen_nominal_state) & limits) -> (SENSTATE = sen_fault_state))", "(H (((senstate = sen_nominal_state) & limits) -> (SENSTATE = sen_fault_state)))"),
    ("FSM-011", "(((senstate = sen_nominal_state) & (! request)) -> (SENSTATE = sen_transition_state))", "(H (((senstate = sen_nominal_state) & (! request)) -> (SENSTATE = sen_transition_state)))"),
    ("FSM-012", "((((senstate = sen_fault_state) & (! request)) & (! limits)) -> (SENSTATE = sen_transition_state))", "(H ((((senstate = sen_fault_state) & (! request)) & (! limits)) -> (SENSTATE = sen_transition_state)))"),
    ("FSM-013", "(((senstate = sen_transition_state) & request) -> (SENSTATE = sen_nominal_state))", "(H (((senstate = sen_transition_state) & request) -> (SENSTATE = sen_nominal_state)))"),
];

/// FRET's internal constants for the case study, from the same file.
const FRET_CONSTANTS: [(&str, f64); 7] = [
    ("ap_transition_state", 0.0),
    ("ap_nominal_state", 1.0),
    ("ap_maneuver_state", 2.0),
    ("ap_standby_state", 3.0),
    ("sen_nominal_state", 0.0),
    ("sen_transition_state", 1.0),
    ("sen_fault_state", 2.0),
];

/// FRET's past-time temporal logic, as the formulas above use it, at position i of a trace:
/// `Y f` holds when i > 0 and f held at i − 1; `Z f` when i = 0 or f held at i − 1; `H f` when f
/// held at every position up to i, and `O f` at some; `O[a,b] f` when f held at some position
/// from max(0, i − b) to i − a. `!`, `&`, `|`, `->` and `=` are as usual.
#[derive(Clone, Debug)]
enum Pt {
    Const(bool),
    Prop(String),
    Eq(String, String),
    Not(Box<Pt>),
    And(Box<Pt>, Box<Pt>),
    Or(Box<Pt>, Box<Pt>),
    Implies(Box<Pt>, Box<Pt>),
    Y(Box<Pt>),
    Z(Box<Pt>),
    H(Box<Pt>),
    O(Box<Pt>),
    OBetween(usize, usize, Box<Pt>),
}

/// Parses a formula in FRET's SMV syntax: `->` binds loosest and to the right, then `|`, `&`,
/// the prefix operators, and `=`.
struct PtParser {
    tokens: Vec<String>,
    at: usize,
}

impl PtParser {
    fn parse(text: &str) -> Pt {
        let chars: Vec<char> = text.chars().collect();
        let mut tokens = Vec::new();
        let mut i = 0;
        while i < chars.len() {
            let c = chars[i];
            let word = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '.';
            if c.is_whitespace() {
                i += 1;
            } else if word(c) {
                let start = i;
                while i < chars.len() && word(chars[i]) {
                    i += 1;
                }
                tokens.push(chars[start..i].iter().collect());
            } else if matches!((c, chars.get(i + 1)), ('-', Some('>')) | ('<', Some('='))) {
                tokens.push(chars[i..i + 2].iter().collect());
                i += 2;
            } else {
                tokens.push(c.to_string());
                i += 1;
            }
        }
        let mut parser = PtParser { tokens, at: 0 };
        let formula = parser.implies();
        assert_eq!(parser.at, parser.tokens.len(), "{text}: unread tokens");
        formula
    }

    fn peek(&self) -> Option<&str> {
        self.tokens.get(self.at).map(String::as_str)
    }

    fn next(&mut self) -> String {
        self.at += 1;
        self.tokens.get(self.at - 1).cloned().expect("the formula ends early")
    }

    fn expect(&mut self, token: &str) {
        assert_eq!(self.next(), token);
    }

    fn number(&mut self) -> usize {
        self.next().parse().expect("a whole number")
    }

    fn implies(&mut self) -> Pt {
        let lhs = self.or();
        if self.peek() == Some("->") {
            self.at += 1;
            return Pt::Implies(Box::new(lhs), Box::new(self.implies()));
        }
        lhs
    }

    fn or(&mut self) -> Pt {
        let mut f = self.and();
        while self.peek() == Some("|") {
            self.at += 1;
            f = Pt::Or(Box::new(f), Box::new(self.and()));
        }
        f
    }

    fn and(&mut self) -> Pt {
        let mut f = self.unary();
        while self.peek() == Some("&") {
            self.at += 1;
            f = Pt::And(Box::new(f), Box::new(self.unary()));
        }
        f
    }

    fn unary(&mut self) -> Pt {
        let op: fn(Box<Pt>) -> Pt = match self.peek() {
            Some("!") => Pt::Not,
            Some("Y") => Pt::Y,
            Some("Z") => Pt::Z,
            Some("H") => Pt::H,
            Some("O") => Pt::O,
            _ => return self.atom(),
        };
        self.at += 1;
        if matches!(self.tokens[self.at - 1].as_str(), "O") && self.peek() == Some("[") {
            self.at += 1;
            let (a, b) = match self.next().as_str() {
                "<=" => (0, self.number()),
                "<" => (0, self.number() - 1),
                a => {
                    let a = a.parse().expect("a whole number");
                    self.expect(",");
                    (a, self.number())
                }
            };
            self.expect("]");
            return Pt::OBetween(a, b, Box::new(self.unary()));
        }
        op(Box::new(self.unary()))
    }

    fn atom(&mut self) -> Pt {
        let token = self.next();
        match token.as_str() {
            "(" => {
                let f = self.implies();
                self.expect(")");
                f
            }
            "TRUE" => Pt::Const(true),
            "FALSE" => Pt::Const(false),
            _ if self.peek() == Some("=") => {
                self.at += 1;
                Pt::Eq(token, self.next())
            }
            _ => Pt::Prop(token),
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Term {
    Number(f64),
    Variable(usize),
}

enum Node {
    Const(bool),
    Prop(usize),
    Eq(Term, Term),
    Not(usize),
    And(usize, usize),
    Or(usize, usize),
    Implies(usize, usize),
    Y(usize),
    Z(usize),
    H(usize),
    O(usize),
    OBetween(usize, usize, usize),
}

/// A formula read one position at a time, as a machine: its state is what its temporal
/// operators remember of the positions before. Subformulas come before the formulas that
/// contain them.
struct PtMonitor {
    nodes: Vec<Node>,
    /// The formula's variables, in order of first appearance, and for each, the numbers it is
    /// compared with, if it is compared with any.
    variables: Vec<(String, Vec<f64>)>,
}

/// A value for each of a formula's variables, in the order of `PtMonitor::variables`.
type Letter = Vec<f64>;

impl PtMonitor {
    fn new(formula: &Pt) -> PtMonitor {
        let mut monitor = PtMonitor { nodes: Vec::new(), variables: Vec::new() };
        monitor.add(formula);
        monitor
    }

    fn variable(&mut self, name: &str) -> usize {
        match self.variables.iter().position(|(n, _)| n == name) {
            Some(k) => k,
            None => {
                self.variables.push((name.to_string(), Vec::new()));
                self.variables.len() - 1
            }
        }
    }

    fn term(&mut self, name: &str) -> Term {
        if let Ok(x) = name.parse() {
            return Term::Number(x);
        }
        match FRET_CONSTANTS.iter().find(|(n, _)| *n == name) {
            Some(&(_, x)) => Term::Number(x),
            None => Term::Variable(self.variable(name)),
        }
    }

    fn add(&mut self, f: &Pt) -> usize {
        let node = match f {
            Pt::Const(b) => Node::Const(*b),
            Pt::Prop(name) => Node::Prop(self.variable(name)),
            Pt::Eq(a, b) => {
                let (a, b) = (self.term(a), self.term(b));
                match (a, b) {
                    (Term::Variable(k), Term::Number(x)) | (Term::Number(x), Term::Variable(k)) => self.variables[k].1.push(x),
                    _ => panic!("{f:?}: only a variable compared with a number is expected"),
                }
                Node::Eq(a, b)
            }
            Pt::Not(a) => Node::Not(self.add(a)),
            Pt::And(a, b) => Node::And(self.add(a), self.add(b)),
            Pt::Or(a, b) => Node::Or(self.add(a), self.add(b)),
            Pt::Implies(a, b) => Node::Implies(self.add(a), self.add(b)),
            Pt::Y(a) => Node::Y(self.add(a)),
            Pt::Z(a) => Node::Z(self.add(a)),
            Pt::H(a) => Node::H(self.add(a)),
            Pt::O(a) => Node::O(self.add(a)),
            Pt::OBetween(lo, hi, a) => {
                assert!(lo <= hi && *hi < 64, "{f:?}");
                Node::OBetween(*lo, *hi, self.add(a))
            }
        };
        self.nodes.push(node);
        self.nodes.len() - 1
    }

    fn names(&self) -> Vec<&str> {
        self.variables.iter().map(|(n, _)| n.as_str()).collect()
    }

    /// The state before the first position: whether a position has been read, then one word
    /// per subformula.
    fn start(&self) -> Vec<u64> {
        vec![0; self.nodes.len() + 1]
    }

    /// The formula's value at the next position, which reads `letter`, and the state after it.
    /// `Y` and `Z` remember their operand's last value; `H` and `O` their own; `O[a,b]` its
    /// operand's values at the last b positions, one bit each.
    fn step(&self, state: &[u64], letter: &[f64]) -> (bool, Vec<u64>) {
        let started = state[0] == 1;
        let term = |t: Term| match t {
            Term::Number(x) => x,
            Term::Variable(k) => letter[k],
        };
        let mut value = vec![false; self.nodes.len()];
        let mut next = vec![0; self.nodes.len() + 1];
        next[0] = 1;
        for (k, node) in self.nodes.iter().enumerate() {
            let memory = state[k + 1];
            value[k] = match *node {
                Node::Const(b) => b,
                Node::Prop(v) => letter[v] != 0.0,
                Node::Eq(a, b) => term(a) == term(b),
                Node::Not(a) => !value[a],
                Node::And(a, b) => value[a] && value[b],
                Node::Or(a, b) => value[a] || value[b],
                Node::Implies(a, b) => !value[a] || value[b],
                Node::Y(_) => started && memory == 1,
                Node::Z(_) => !started || memory == 1,
                Node::H(a) => value[a] && (!started || memory == 1),
                Node::O(a) => value[a] || (started && memory == 1),
                Node::OBetween(lo, hi, a) => (lo == 0 && value[a]) || (lo.max(1)..=hi).any(|d| memory >> (d - 1) & 1 == 1),
            };
            next[k + 1] = match *node {
                Node::Y(a) | Node::Z(a) => value[a] as u64,
                Node::H(_) | Node::O(_) => value[k] as u64,
                Node::OBetween(_, hi, a) => ((memory << 1) | value[a] as u64) & ((1 << hi) - 1),
                _ => 0,
            };
        }
        (value[self.nodes.len() - 1], next)
    }

    /// The formula's value at each position of `trace`.
    fn run(&self, trace: &[&Letter]) -> Vec<bool> {
        let mut state = self.start();
        trace
            .iter()
            .map(|letter| {
                let (value, next) = self.step(&state, letter);
                state = next;
                value
            })
            .collect()
    }

    /// The number of states of the smallest machine that reads one letter of `alphabet` per
    /// position and gives the formula's value there: the states reachable from the start, merged
    /// by Moore's partition refinement.
    fn minimal_states(&self, alphabet: &[Letter]) -> usize {
        let mut states = vec![self.start()];
        let mut index = HashMap::from([(self.start(), 0)]);
        let mut table: Vec<Vec<(bool, usize)>> = Vec::new();
        while table.len() < states.len() {
            let current = states[table.len()].clone();
            let mut row = Vec::new();
            for letter in alphabet {
                let (value, next) = self.step(&current, letter);
                let target = *index.entry(next.clone()).or_insert_with(|| {
                    states.push(next);
                    states.len() - 1
                });
                row.push((value, target));
            }
            table.push(row);
        }
        let mut class = vec![0; states.len()];
        let mut count = 1;
        loop {
            let mut ids = HashMap::new();
            let refined: Vec<usize> = (0..states.len())
                .map(|s| {
                    let signature = (class[s], table[s].iter().map(|&(v, t)| (v, class[t])).collect::<Vec<_>>());
                    let id = ids.len();
                    *ids.entry(signature).or_insert(id)
                })
                .collect();
            if ids.len() == count {
                return count;
            }
            (class, count) = (refined, ids.len());
        }
    }
}

/// Every letter over the variables of `monitor`: 0 and 1 for a boolean, and for a variable
/// compared with numbers, each of those numbers, the least whole number ≥ 0 that is none of
/// them, and `extra`. The formulas only compare such a variable with numbers, so the numbers it
/// is not compared with are one class, and FRET's verdict is the same on any of them.
fn alphabet(monitor: &PtMonitor, extra: &[f64]) -> Vec<Letter> {
    let domains: Vec<Vec<f64>> = monitor
        .variables
        .iter()
        .map(|(_, compared)| {
            if compared.is_empty() {
                return vec![0.0, 1.0];
            }
            let mut values = compared.clone();
            values.sort_by(f64::total_cmp);
            values.dedup();
            let other = (0..).map(|n| n as f64).find(|n| !compared.contains(n)).unwrap();
            values.push(other);
            values.extend(extra.iter().filter(|x| !compared.contains(*x)));
            values
        })
        .collect();
    let mut letters = vec![Vec::new()];
    for domain in &domains {
        letters = letters.iter().flat_map(|l| domain.iter().map(move |&x| [l.clone(), vec![x]].concat())).collect();
    }
    letters
}

/// The traces of length `length` over `letters`, in the order of a counter in base
/// `letters.len()`; `index` selects one.
fn trace(letters: &[Letter], length: usize, mut index: usize) -> Vec<&Letter> {
    let mut trace = Vec::with_capacity(length);
    for _ in 0..length {
        trace.push(&letters[index % letters.len()]);
        index /= letters.len();
    }
    trace
}

/// A trace as ISN lists, one stream per variable, with the variable's value at whole ticks
/// from 0: the inputs that examples/fret_fsm.isn leaves free.
fn isn_trace(names: &[&str], trace: &[&Letter]) -> String {
    let mut text = String::new();
    for (k, name) in names.iter().enumerate() {
        text += &format!("\n{name}() {{\n");
        for (tick, letter) in trace.iter().enumerate() {
            text += &format!("    [{tick}ₜ] : {},\n", letter[k]);
        }
        text += "}\n";
    }
    text
}

fn show_trace(names: &[&str], trace: &[&Letter]) -> String {
    let letters: Vec<String> = trace
        .iter()
        .map(|l| names.iter().zip(l.iter()).map(|(n, x)| format!("{n}={x}")).collect::<Vec<_>>().join(" "))
        .collect();
    letters.join("; ")
}

/// A reading of 0 or 1, as false or true.
fn bit(reading: &Reading) -> Option<bool> {
    match key(reading) {
        Some("0") => Some(false),
        Some("1") => Some(true),
        _ => None,
    }
}

/// Runs `check` on every index below `count`, on every core, and collects what it reports.
fn on_every_core(count: usize, check: impl Fn(usize) -> Option<String> + Sync) -> Vec<String> {
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
    let next = AtomicUsize::new(0);
    let found = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..threads {
            scope.spawn(|| {
                loop {
                    let k = next.fetch_add(1, Ordering::Relaxed);
                    if k >= count {
                        break;
                    }
                    if let Some(report) = check(k) {
                        found.lock().unwrap().push(report);
                    }
                }
            });
        }
    });
    found.into_inner().unwrap()
}

/// Fails with the first disagreements, if there are any.
fn no_disagreements(what: &str, found: Vec<String>) {
    let shown: Vec<&String> = found.iter().take(20).collect();
    assert!(found.is_empty(), "{what}: {} disagreements, the first:\n{shown:#?}", found.len());
}

const FRET_EXAMPLE: &str = include_str!("../examples/fret_fsm.isn");

/// The ISN name of a FRET requirement: FSM-006 is `fsm_006`.
fn isn_name(id: &str) -> String {
    id.to_lowercase().replace('-', "_")
}

/// The right-hand side of the monitor `name` in examples/fret_fsm.isn, which must apply a
/// timing pattern to the requirement's condition stream, and the pattern and its duration:
/// `always(name_condition)`, or `for_ticks(name_condition, nₜ)` or
/// `within_ticks(name_condition, nₜ)`.
fn isn_monitor(name: &str) -> (String, String, Option<usize>) {
    let prefix = format!("{name}: ");
    let line = FRET_EXAMPLE.lines().find(|l| l.starts_with(&prefix)).unwrap_or_else(|| panic!("no monitor {name}"));
    let rhs = line[prefix.len()..].trim().to_string();
    let (pattern, args) = rhs.strip_suffix(')').and_then(|r| r.split_once('(')).expect("a pattern applied to a condition");
    let args: Vec<&str> = args.split(", ").collect();
    assert_eq!(args[0], format!("{name}_condition"), "{line}");
    let duration = args.get(1).map(|n| n.strip_suffix('ₜ').and_then(|n| n.parse().ok()).expect("a whole duration"));
    assert!(matches!((pattern, args.len()), ("always", 1) | ("for_ticks" | "within_ticks", 2)), "{line}");
    (rhs.clone(), pattern.to_string(), duration)
}

/// The number of states of a timing pattern of examples/fret_fsm.isn, seen as a machine that
/// reads the condition at each tick and gives the monitor's reading there. It is read off the
/// ISN text, not measured: each pattern reads the condition only at the tick and before it, and
/// - `always(r)` reads `not(r)` from 0 on, so it depends on the tick's condition alone:
///   1 state;
/// - `for_ticks(r, nₜ)` reads `not(r)` at ticks 0 to n and 0 after, so it depends on the
///   tick's condition and on which of 0, 1, ..., n, or later, the tick is: n + 2 states;
/// - `within_ticks(r, nₜ)` reads 0 before n, and from n on reads 1 exactly when r has read 0 at
///   every tick so far, so it depends on whether r has read 1 yet (1 state once it has) and,
///   until then, on which of 0, 1, ..., n − 1, or later, the tick is: n + 2 states.
fn isn_pattern_states(pattern: &str, duration: Option<usize>) -> usize {
    match (pattern, duration) {
        ("always", None) => 1,
        ("for_ticks" | "within_ticks", Some(n)) => n + 2,
        _ => panic!("{pattern}"),
    }
}

/// FRET's formula `(H ψ)` as ψ, the formula the monitor's reading at each tick must negate.
fn under_h(formula: &str) -> Pt {
    match PtParser::parse(formula) {
        Pt::H(psi) => *psi,
        f => panic!("{formula} is not (H ψ): {f:?}"),
    }
}

/// Compiles `source`, reads `stream` at ticks 0 to `length` − 1, and returns the readings as
/// bits, or what was read instead.
fn read_bits(source: &str, stream: &str, length: usize) -> Result<Vec<bool>, String> {
    let model = Model::compile(source);
    let errors: Vec<_> = model.diagnostics().iter().filter(|d| d.severity == Severity::Error).collect();
    if !errors.is_empty() {
        return Err(format!("{errors:?}"));
    }
    let query = model.query(stream).map_err(|d| format!("{d:?}"))?;
    (0..length)
        .map(|tick| {
            let reading = query.read(&whole(tick as u64), None);
            bit(&reading).ok_or_else(|| format!("at {tick}: {reading:?}"))
        })
        .collect()
}

/// Compares a monitor's readings with FRET's on one trace: at each tick the monitor must read
/// 1 exactly where ψ is false, and FRET's formula `H ψ` must be true exactly while the monitor
/// has read 0 at every tick so far.
fn compare(readings: &[bool], psi: &[bool], verdicts: &[bool]) -> Option<String> {
    let mut clean = true;
    for (tick, (&broken, &holds)) in readings.iter().zip(psi).enumerate() {
        clean &= !broken;
        if broken == holds {
            return Some(format!("at {tick}: monitor {}, ψ {holds}", broken as u8));
        }
        if verdicts[tick] != clean {
            return Some(format!("at {tick}: FRET's formula {}, monitor clean so far: {clean}", verdicts[tick]));
        }
    }
    None
}

/// Values for the numeric variables in the conditions check besides those `alphabet` always
/// includes: FRET declares state and senstate as doubles, so a negative and a non-whole value
/// exercise ISN's `eq` where FRET's verdict is already fixed by the class of its value.
const FRET_EXTRA_VALUES: [f64; 2] = [-1.0, 2.5];

#[test]
fn fret_fsm_conditions_agree_with_fret() {
    compile(FRET_EXAMPLE);
    for (id, condition, _) in FRET_FSM {
        let name = isn_name(id);
        let fret = PtMonitor::new(&PtParser::parse(condition));
        let letters = alphabet(&fret, &FRET_EXTRA_VALUES);
        let names = fret.names();
        let found = on_every_core(letters.len(), |k| {
            let letter = [&letters[k]];
            let expected = fret.run(&letter);
            let source = format!("{FRET_EXAMPLE}{}", isn_trace(&names, &letter));
            match read_bits(&source, &format!("{name}_condition"), 1) {
                Ok(read) if read == expected => None,
                Ok(read) => Some(format!("{id} at {}: ISN {}, FRET {}", show_trace(&names, &letter), read[0], expected[0])),
                Err(e) => Some(format!("{id} at {}: {e}", show_trace(&names, &letter))),
            }
        });
        no_disagreements(id, found);
        eprintln!("fret {id}: condition agrees on all {} letters over {names:?}", letters.len());
    }
}

#[test]
fn fret_fsm_timings_agree_with_fret() {
    let bits: Vec<Letter> = vec![vec![0.0], vec![1.0]];
    for (id, condition, formula) in FRET_FSM {
        let name = isn_name(id);
        // FRET's formula with the condition replaced by one proposition R: the timing alone.
        assert_eq!(formula.matches(condition).count(), 1, "{id}: the condition appears once in the formula");
        let timing = formula.replacen(condition, "R", 1);
        let fret_psi = PtMonitor::new(&under_h(&timing));
        let fret_whole = PtMonitor::new(&PtParser::parse(&timing));
        assert_eq!(fret_psi.names(), ["R"], "{id}: {timing}");

        // The bound: two machines with n₁ and n₂ states that give different outputs on some
        // input give different outputs at the end of one of length at most n₁ + n₂ − 1 (Moore,
        // 1956: refine the states of the two side by side by their outputs; each round that
        // changes anything adds a class, there are at most n₁ + n₂ classes, and the first round
        // already has two if the machines differ at all). FRET's count is computed from its
        // formula; ISN's is read off the pattern's text (`isn_pattern_states`), which also says
        // the monitor reads the condition only at the tick and before, so reading every tick
        // of every sequence of that length covers every shorter sequence too.
        //
        // Together with the conditions check, this covers every trace of every length: the
        // monitor is the pattern applied to the condition stream, which reads one tick's values
        // only, and FRET's formula is this one with the condition in place of R.
        let (rhs, pattern, duration) = isn_monitor(&name);
        let fret_states = fret_psi.minimal_states(&bits);
        let isn_states = isn_pattern_states(&pattern, duration);
        let length = fret_states + isn_states - 1;

        assert_eq!(rhs.matches(&format!("{name}_condition")).count(), 1);
        let check = format!("\ncheck: {}\n", rhs.replace(&format!("{name}_condition"), "bits"));
        let count = 1 << length;
        let start = Instant::now();
        let found = on_every_core(count, |k| {
            let r = trace(&bits, length, k);
            let source = format!("{FRET_EXAMPLE}{}{check}", isn_trace(&["bits"], &r));
            let shown = || show_trace(&["R"], &r);
            match read_bits(&source, "check", length) {
                Ok(read) => compare(&read, &fret_psi.run(&r), &fret_whole.run(&r)).map(|e| format!("{id} on {}: {e}", shown())),
                Err(e) => Some(format!("{id} on {}: {e}", shown())),
            }
        });
        no_disagreements(id, found);
        eprintln!(
            "fret {id}: {pattern}, FRET {fret_states} states, ISN {isn_states}: all {count} condition sequences of length {length} agree ({:.2?})",
            start.elapsed()
        );
    }
}

/// The trace length for the end-to-end check, a test argument chosen for cost: every trace of
/// length 1 to 3 over each requirement's variables, which for FSM-001's 32 letters is 33,824
/// traces. It is no bound on its own for FSM-006 and FSM-007, whose timings need 13 ticks;
/// for those, the two checks above together are the complete one.
const FRET_TRACE_LENGTH: usize = 3;

#[test]
fn fret_fsm_monitors_agree_with_fret_on_every_short_trace() {
    for (id, _, formula) in FRET_FSM {
        let name = isn_name(id);
        let fret_psi = PtMonitor::new(&under_h(formula));
        let fret_whole = PtMonitor::new(&PtParser::parse(formula));
        let names = fret_whole.names();
        assert_eq!(fret_psi.names(), names);
        let letters = alphabet(&fret_whole, &[]);
        let start = Instant::now();
        let mut total = 0;
        for length in 1..=FRET_TRACE_LENGTH {
            let count = letters.len().pow(length as u32);
            total += count;
            let found = on_every_core(count, |k| {
                let r = trace(&letters, length, k);
                let source = format!("{FRET_EXAMPLE}{}", isn_trace(&names, &r));
                let found = match read_bits(&source, &name, length) {
                    Ok(read) => compare(&read, &fret_psi.run(&r), &fret_whole.run(&r)),
                    Err(e) => Some(e),
                };
                found.map(|e| format!("{id} on {}: {e}", show_trace(&names, &r)))
            });
            no_disagreements(id, found);
        }
        eprintln!(
            "fret {id}: all {total} traces of length 1 to {FRET_TRACE_LENGTH} over {} letters agree ({:.2?})",
            letters.len(),
            start.elapsed()
        );
    }
}
