//! The README is the specification. These tests read it directly.

use isn::diag::{Source, render_all};
use isn::parse::parse;

pub struct Block {
    pub line: usize,
    pub text: String,
}

pub fn readme() -> String {
    std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/README.md")).unwrap()
}

/// Every block fenced as ```lang, with the README line of its first line.
pub fn fenced_blocks(readme: &str, lang: &str) -> Vec<Block> {
    let open = format!("```{lang}");
    let mut out = Vec::new();
    let mut cur: Option<Block> = None;
    for (i, line) in readme.lines().enumerate() {
        match &mut cur {
            None if line.trim_start() == open => cur = Some(Block { line: i + 2, text: String::new() }),
            Some(_) if line.trim_start() == "```" => out.push(cur.take().unwrap()),
            Some(b) => {
                b.text.push_str(line);
                b.text.push('\n');
            }
            None => {}
        }
    }
    out
}

/// Every ```text block: the grammar, the read algorithm in pseudo-code, and checker output.
pub fn text_blocks(readme: &str) -> Vec<Block> {
    fenced_blocks(readme, "text")
}

/// Every ```isn program.
pub fn isn_blocks(readme: &str) -> Vec<Block> {
    fenced_blocks(readme, "isn").into_iter().filter(is_program).collect()
}

/// Blocks that are not ISN programs: the grammar, the read algorithm in pseudo-code, and the
/// output of the command line.
fn is_program(b: &Block) -> bool {
    let first = b.text.trim_start();
    !["/*", "read(", "usage:", "error:", "warning:", "hint:", "info:"].iter().any(|p| first.starts_with(p))
}

#[test]
fn no_program_hides_in_a_text_fence() {
    let readme = readme();
    let hidden: Vec<usize> = text_blocks(&readme).iter().filter(|b| is_program(b)).map(|b| b.line).collect();
    assert!(hidden.is_empty(), "```text blocks at README lines {hidden:?} look like programs: fence them as ```isn");
}

#[test]
fn every_program_in_the_readme_parses() {
    let readme = readme();
    let mut failures = String::new();
    let mut count = 0;
    for b in isn_blocks(&readme).iter() {
        count += 1;
        let p = parse(&b.text);
        if !p.diags.is_empty() {
            let name = format!("README.md block at line {}", b.line);
            failures.push_str(&render_all(&p.diags, &Source::new(&name, &b.text)));
            failures.push_str("\n\n");
        }
    }
    assert!(failures.is_empty(), "{failures}");
    assert!(count >= 30, "found only {count} program blocks");
}

#[test]
fn the_readme_grammar_is_isn_ebnf() {
    let readme = readme();
    let ebnf = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/isn.ebnf")).unwrap();
    let block = text_blocks(&readme).into_iter().find(|b| b.text.starts_with("/*")).expect("a grammar block");
    assert_eq!(block.text.trim_end(), ebnf.replace("\r\n", "\n").trim_end());
}

/// build_readme.py writes a "Tested by" link under each block a test reads. A test edited without
/// rebuilding the README moves its lines, and this catches the stale link.
#[test]
fn every_tested_by_link_points_at_its_test() {
    let readme = readme();
    let src = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/readme.rs")).unwrap();
    let src: Vec<&str> = src.lines().collect();
    let mut links = 0;
    for piece in readme.split("[`").skip(1) {
        let Some((name, rest)) = piece.split_once("`](tests/readme.rs#L") else { continue };
        let (lo, hi) = rest.split_once(')').unwrap().0.split_once("-L").unwrap();
        let (lo, hi): (usize, usize) = (lo.parse().unwrap(), hi.parse().unwrap());
        let stale = "README.md is stale: run build_readme.py";
        assert!(src[lo - 1].starts_with(&format!("fn {name}(")), "`{name}` is not at line {lo}. {stale}");
        assert_eq!(src[hi - 1], "}", "`{name}` does not end at line {hi}. {stale}");
        links += 1;
    }
    assert!(links >= 20, "found only {links} test links");
}

// ---- readings ----

use isn::api::{Request, respond};
use isn::desugar::{compile, lower_value};
use isn::diag::{Severity, render};
use isn::num::Num;
use isn::parse::parse_value;
use isn::read::{Reading, line_of, read};
use std::io::Write;
use std::process::{Command, Stdio};

/// The one README block in `blocks` whose first line starts with `first` and which contains `has`.
/// build_readme.py finds the same block, to link it to the test that reads it.
fn fetch(blocks: Vec<Block>, lang: &str, first: &str, has: &str) -> String {
    let found: Vec<Block> = blocks
        .into_iter()
        .filter(|b| b.text.lines().next().is_some_and(|l| l.starts_with(first)) && b.text.contains(has))
        .collect();
    assert_eq!(found.len(), 1, "expected one ```{lang} block starting `{first}` containing `{has}`");
    found.into_iter().next().unwrap().text
}

/// The ```isn program that starts with `first` and contains `has`.
fn block(first: &str, has: &str) -> String {
    fetch(isn_blocks(&readme()), "isn", first, has)
}

/// The ```text block that starts with `first` and contains `has`, without its final line break.
fn text_block(first: &str, has: &str) -> String {
    fetch(text_blocks(&readme()), "text", first, has).trim_end().to_string()
}

/// The ```json block that starts with `first` and contains `has`, parsed.
fn json_block(first: &str, has: &str) -> serde_json::Value {
    let text = fetch(fenced_blocks(&readme(), "json"), "json", first, has);
    serde_json::from_str(&text).unwrap_or_else(|e| panic!("```json block `{first}`: {e}"))
}

/// The notation's Unicode, spelled in the language's ASCII (README VII.A).
fn ascii(src: &str) -> String {
    [("⇒", "=>"), ("ₜ", "_t"), ("·", "*"), ("²", "^2"), ("∞", "inf"), ("−", "-")]
        .iter()
        .fold(src.to_string(), |s, (u, a)| s.replace(u, a))
}

/// What `isn check` prints for `src` as the file `file`.
fn checked(file: &str, src: &str) -> String {
    let (_, diags) = compile(src);
    assert!(!diags.is_empty(), "{file} has no errors");
    render_all(&diags, &Source::new(file, src)).trim_end().to_string()
}

/// The error a read ends in, rendered as `isn check` renders a diagnostic.
fn report(file: &str, src: &str, query: &str, at: &str) -> String {
    let r = reading(src, query, at);
    let d = r.to_diagnostic().unwrap_or_else(|| panic!("`{query}` at {at} is not an error: {r}"));
    render(&d, &Source::new(file, src)).trim_end().to_string()
}

fn reading(src: &str, query: &str, at: &str) -> Reading {
    let (prog, diags) = compile(src);
    assert!(diags.iter().all(|d| d.severity != Severity::Error), "{}", render_all(&diags, &Source::new("fixture", src)));
    let (q, d) = parse_value(query);
    assert!(d.is_empty(), "query `{query}` did not parse");
    let (at, d) = parse_value(at);
    assert!(d.is_empty());
    let at = read(&prog, &lower_value(&at, &mut Vec::new()), &Num::zero(), None).as_num().expect("a numeric coordinate");
    read(&prog, &lower_value(&q, &mut Vec::new()), &at, Some(2_000))
}

#[track_caller]
fn check(src: &str, query: &str, table: &[(&str, &str)]) {
    for (at, want) in table {
        let got = reading(src, query, at).to_string();
        assert_eq!(&got, want, "`{query}` at {at}");
    }
}

/// The source line that supplied each key of a block reading.
fn lines(src: &str, r: &Reading) -> Vec<(String, usize)> {
    let Reading::Value { value: isn::read::Value::Block(kv), .. } = r else { panic!("not a block: {r}") };
    kv.iter()
        .map(|(k, r)| match r {
            Reading::Value { from: Some(s), .. } => (k.clone(), line_of(src, s.start)),
            r => panic!("`{k}` has no provenance: {r}"),
        })
        .collect()
}

#[test]
fn i_the_ball() {
    let ball = block("ball(", "velocity: speed");
    check(&ball, "ball(0_t)", &[
        ("-1", "no value"),
        ("0", "{ velocity: falling }"),
        ("1", "{ velocity: falling }"),
        ("1.99", "{ velocity: falling }"),
        ("2", "{ velocity: stopped, mass: empty }"),
        ("2.01", "{ velocity: speed, mass: empty }"),
        ("3", "{ velocity: speed, mass: empty }"),
        ("100", "{ velocity: speed, mass: empty }"),
    ]);
    assert_eq!(lines(&ball, &reading(&ball, "ball(0_t)", "1")), [("velocity".into(), 3)]);
    assert_eq!(lines(&ball, &reading(&ball, "ball(0_t)", "2")), [("velocity".into(), 10), ("mass".into(), 7)]);
    assert_eq!(lines(&ball, &reading(&ball, "ball(0_t)", "3")), [("velocity".into(), 6), ("mass".into(), 7)]);
}

#[test]
fn ii_b_signal() {
    let s = block("signal()", "");
    check(&s, "signal", &[("-1", "0"), ("0", "1"), ("2.5", "1"), ("3", "2"), ("5", "1"), ("5.01", "0"), ("6", "0")]);
}

#[test]
fn ii_b_1_streams_are_passive() {
    let src = format!("{}\n{}", block("signal()", ""), block("ahead(c)", ""));
    for (at, signal, ahead) in [("-2", "0", "0"), ("-1", "0", "1"), ("2", "1", "2"), ("4", "1", "1"), ("4.5", "1", "0")] {
        check(&src, "signal", &[(at, signal)]);
        check(&src, &format!("ahead({at})"), &[(at, ahead)]);
    }
}

#[test]
fn ii_b_2_every_value_has_a_scope() {
    assert_eq!(checked("bad.isn", "bad() {\n    3,\n}\n"), text_block("error: expected an entry, found a number", ""));
    check(&block("flat()", ""), "flat", &[("-1", "0"), ("0", "0"), ("2", "0"), ("5", "0")]);
}

#[test]
fn ii_b_3_the_name_value_shorthand() {
    let limits = block("limit: 40", "limit2()");
    for at in ["-inf", "-5", "0", "1000", "inf"] {
        check(&limits, "limit", &[(at, "40")]);
        check(&limits, "limit2", &[(at, "40")]);
    }
    let halves = block("half(x): x / 2", "half2(x)");
    for at in ["-5", "0", "inf"] {
        check(&halves, "half(3)", &[(at, "1.5")]);
        check(&halves, "half2(3)", &[(at, "1.5")]);
    }
    let open = "{ state: open, alarm: on }";
    check(&block("door()", ""), "door", &[("1", "{ state: closed }"), ("2", open), ("3", open), ("4", open), ("5", "{ state: closed }")]);
    let mark = block("mark(xₜ)", "");
    let tagged = mark.replace("[xₜ] : 1", "xₜ: 1");
    assert_ne!(tagged, mark);
    assert_eq!(checked("mark.isn", &tagged), text_block("error: a definition name takes no subscript", ""));
    check(&mark, "mark(2_t)", &[("2", "1"), ("1", "no value"), ("2.5", "no value")]);
}

#[test]
fn ii_b_4_lists() {
    let xs = block("xs()", "");
    check(&xs, "xs", &[("2", "4"), ("2.5", "no value"), ("5", "no value")]);
    let nth = format!("{xs}\n{}", block("nth(list, i)", ""));
    check(&nth, "nth(xs, 2)", &[("0", "4")]);
    check(&nth, "nth(xs, 2.5)", &[("0", "no value")]);
    check(&nth, "nth(xs, 7)", &[("0", "no value")]);
    let top = format!("{}\n{}", block("top()", ""), block("nth(list, i)", ""));
    assert_eq!(report("top.isn", &top, "top", "0"), text_block("error: `nth` takes 2 inputs", ""));
}

#[test]
fn ii_c_later_wins_per_key() {
    let s = block("s()", "mass: full");
    check(&s, "s", &[
        ("0.5", "{ velocity: falling, mass: full }"),
        ("1.5", "{ velocity: speed, mass: full }"),
        ("3", "{ velocity: speed }"),
    ]);
}

#[test]
fn ii_c_top_down_at_the_same_coordinate() {
    let b = block("boost(c)", "");
    for (at, want) in [("-1", "2"), ("0", "20"), ("0.5", "20"), ("1", "20"), ("2", "2")] {
        check(&b, &format!("boost({at})"), &[(at, want)]);
    }
    let lone = b.replace("    [⇒] : 2,\n", "");
    assert_ne!(lone, b);
    check(&lone, "boost(0.5)", &[("0.5", "error: `boost` reads itself at the coordinate it is defining")]);
    check(&lone, "boost(2)", &[("2", "no value")]);
}

#[test]
fn ii_d_undefined_and_the_catcher() {
    let sensor = block("sensor()", "");
    check(&sensor, "sensor", &[("2", "24"), ("3", "undefined"), ("3.5", "undefined"), ("4", "undefined"), ("5", "30")]);
    let both = format!("{sensor}\n{}", block("yaw()", ""));
    for (at, expected) in [("2", "12"), ("3.5", "hold"), ("5", "30")] {
        check(&both, &format!("yaw(sensor({at}_t)_t)"), &[(at, expected)]);
    }
    let without = both.replace("    [undefinedₜ] : hold,\n", "");
    assert_ne!(without, both);
    let r = reading(&without, "yaw(sensor(3.5_t)_t)", "3.5");
    assert!(matches!(r, Reading::Undefined { from } if without[from.start..from.end] == *"undefined"), "{r}");
    let r = reading(&both.replace("[undefinedₜ] : hold,", "[undefinedₜ] : hold,\n    [⇒] : 0,"), "yaw(sensor(3.5_t)_t)", "3.5");
    assert_eq!(r.to_string(), "hold", "a fallback written after the catcher still cannot catch");
}

#[test]
fn ii_d_an_undefined_endpoint() {
    let ramp = block("ramp()", "");
    check(&ramp, "ramp", &[("3", "undefined (unknown coverage)"), ("5", "undefined (unknown coverage)"), ("6", "0")]);
    let r = reading(&ramp, "ramp", "3");
    assert!(matches!(&r, Reading::Unknown { endpoint } if ramp[endpoint.start..endpoint.end].starts_with("undefined")), "{r}");
}

#[test]
fn ii_e_nesting() {
    let late = block("velocity(xₜ, v)", "late(");
    check(&late, "late(0_t)", &[("0.5", "{}"), ("1.5", "{ velocity: falling }"), ("3", "no value")]);
}

#[test]
fn ii_f_values() {
    let readme = readme();
    let table = readme.split("| Written | Reads | Because |").nth(1).unwrap().split("\n\n").next().unwrap();
    let rows: Vec<(String, String)> = table
        .lines()
        .skip(2)
        .map(|l| {
            let cells: Vec<&str> = l.split('`').collect();
            (ascii(cells[1]), cells[3].to_string())
        })
        .collect();
    assert_eq!(rows.len(), 8);
    for (written, reads) in &rows {
        for at in ["0", "-7", "1000"] {
            check("", written, &[(at, reads)]);
        }
    }
    let tick = block("tick()", "");
    check(&tick, "tick(0.1_t + 0.2_t)", &[("0", "1")]);
    check(&tick, "tick", &[("0.3", "1"), ("0.30000000000000004", "0")]);
    check("", "sqrt(4)", &[("0", "≈2")]);
    check("", "sqrt(2)^2", &[("0", "≈2.000000e0")]);
    for (src, why) in [("-inf + inf", "-∞ + ∞"), ("1/0", "division by zero"), ("0*inf", "0·∞")] {
        let e = format!("e() {{\n    [=>] : {src},\n}}\n");
        let r = reading(&e, "e", "0");
        assert!(r.to_string().starts_with("error:"), "{src}: {r}");
        assert!(report("e.isn", &e, "e", "0").contains(why), "{src}");
    }
    let glow = block("glow(x)", "");
    let rows = [("0", "0.6"), ("0.5", "0.7"), ("1", "0.8"), ("2", "1"), ("3", "no value")];
    for (at, g) in rows {
        check(&glow, &format!("glow({at})"), &[(at, g)]);
    }
    let arrow = compile("f() {\n    [0_t => 2_t] : 0.6 => 1.0,\n}\n").1;
    assert!(arrow.iter().any(|d| d.code == "arrow-in-value"));
}

#[test]
fn iii_a_inputs() {
    let src = block("velocity(xₜ, v)", "odometer(");
    let rows = [
        ("velocity(2_t, 3)", ["no value", "3", "3"]),
        ("velocity(2_t, falling)", ["no value", "falling", "falling"]),
        ("odometer(2_t, 3, 5)", ["no value", "9", "9"]),
    ];
    for (call, readings) in rows {
        for (at, want) in ["1", "2", "5"].into_iter().zip(readings) {
            check(&src, call, &[(at, want)]);
        }
    }
    check(&src, "odometer(2_t, 3, 2)", &[("2", "0")]);
}

#[test]
fn iii_b_reading_behind_and_ahead() {
    let ball = block("ball(", "velocity: speed");
    let velocity = |q: &str, at: &str| match reading(&ball, q, at) {
        Reading::Value { value: isn::read::Value::Block(kv), .. } => kv.iter().find(|(k, _)| k == "velocity").unwrap().1.to_string(),
        r => panic!("{r}"),
    };
    let rows = [("1", "falling", "falling", "stopped"), ("2", "stopped", "falling", "speed"), ("3", "speed", "stopped", "speed"), ("4", "speed", "speed", "speed")];
    for (at, now, behind, ahead) in rows {
        assert_eq!(velocity("ball(0_t)", at), now);
        assert_eq!(velocity("ball(0_t + 1_t)", at), behind);
        assert_eq!(velocity("ball(0_t - 1_t)", at), ahead);
    }
}

#[test]
fn iii_b_recurrence() {
    let x = block("x(aₜ)", "");
    check(&x, "x(1_t)", &[("1.5", "1"), ("2", "1.5"), ("2.5", "1.5"), ("3.5", "1.75")]);
    // The direction error is not reported yet: the flipped shift reads until the budget runs out.
    let flipped = x.replace("x(aₜ + 1ₜ)/2", "x(aₜ - 1ₜ)/2");
    assert_ne!(flipped, x);
    assert!(matches!(reading(&flipped, "x(1_t)", "2"), Reading::Unfinished { .. }));
}

#[test]
fn iii_c_cycles_and_totals() {
    let light = block("light(", "");
    check(&light, "light(0_t)", &[("0", "green"), ("31", "yellow"), ("59", "red"), ("60", "green"), ("1000", "red")]);
    let total = format!("{}\n{}", block("xs()", ""), block("running(", ""));
    check(&total, "running(xs, 0_t)", &[("0", "3"), ("1", "4"), ("2", "8"), ("3", "9"), ("4", "14")]);
    let r = reading(&total, "running(xs, 0_t)", "5");
    assert!(matches!(r, Reading::Error(_)), "{r}");
}

#[test]
fn iii_d_1_same_instant_loops() {
    let a = block("a(c)", "a(c) + 1");
    let printed = text_block("error: `a` reads itself", "");
    for at in ["0", "5", "-1000"] {
        assert_eq!(report("loop.isn", &a, "a(1)", at), printed, "at {at}");
    }
}

#[test]
fn iii_d_2_missing_bases() {
    let m = block("m(aₜ)", "count(aₜ)");
    let count = &m;
    assert!(report("m.isn", &m, "m(0_t)", "3").contains("has no value here"));
    let rows = [("-1", "no value", "0"), ("0", "error", "1"), ("2.5", "error", "3"), ("3", "error", "4"), ("100", "error", "101")];
    for (at, of_m, of_count) in rows {
        let got = reading(&m, "m(0_t)", at).to_string();
        assert!(got.starts_with(of_m), "`m` at {at}: {got}");
        check(count, "count(0_t)", &[(at, of_count)]);
    }
}

#[test]
fn iii_d_3_loops_through_other_streams() {
    let pq = block("p()", "[⇒] : p,");
    assert_eq!(report("pq.isn", &pq, "p", "0"), text_block("error: a loop at one coordinate", ""));
    check(&pq, "q", &[("7", "error: a loop at one coordinate: reading `q` at 7 needs itself")]);
}

#[test]
fn iii_d_4_chains_that_run_forever() {
    let endless = block("ping(aₜ)", "[⇒] : pong(aₜ - 1ₜ),\n}");
    check(&endless, "ping(0_t)", &[("0", "unfinished after 2001 steps")]);
    let based = block("ping(aₜ)", "done");
    check(&based, "ping(0_t)", &[("0", "done"), ("0.5", "done"), ("9.5", "done"), ("10", "done")]);
    assert!(matches!(reading(&based, "ping(0_t)", "-2000"), Reading::Unfinished { .. }));
    let generous = |at: &str| {
        let (prog, _) = compile(&based);
        let q = lower_value(&parse_value("ping(0_t)").0, &mut Vec::new());
        let at = read(&prog, &lower_value(&parse_value(at).0, &mut Vec::new()), &Num::zero(), None).as_num().unwrap();
        read(&prog, &q, &at, Some(10_000)).to_string()
    };
    assert_eq!(generous("-2000"), "done", "a host that allows more steps reads `done`");
}

#[test]
fn iii_d_5_accumulation() {
    let drop = include_str!("../examples/bounce.isn").replace("\r\n", "\n");
    for (at, expected) in [
        ("0.5", "3.675"),
        ("1.5", "1.225"),
        ("2.25", "0.30625"),
        ("2.9", "0.00459375"),
        ("2.999", "8967/81920000000"),
        ("3", "0"),
        ("10", "0"),
    ] {
        check(&drop, &format!("drop({at})"), &[(at, expected)]);
    }
    let no_rest = drop.replace("    [3ₜ ⇒] : 0,\n", "");
    assert_ne!(no_rest, drop);
    assert!(matches!(reading(&no_rest, "drop(3)", "3"), Reading::Unfinished { .. }));
}

#[test]
fn iv_free_names_and_units() {
    let ball = format!("{}\n{}", block("ball(", "velocity: speed"), block("falling:", ""));
    for (at, expected) in [
        ("1", "{ velocity: -9.8 }"),
        ("1.5", "{ velocity: -14.7 }"),
        ("2", "{ velocity: 0, mass: empty }"),
        ("3", "{ velocity: speed, mass: empty }"),
    ] {
        check(&format!("{ball}\nposition: {at}\n"), "ball(0_t)", &[(at, expected)]);
    }
    let free = block("ball(", "velocity: speed").replace("2ₜ", "dropₜ");
    check(&free, "ball(0_t)", &[(
        "3",
        "{ velocity: speed, mass: empty } if drop < 3; { velocity: stopped, mass: empty } if drop = 3; { velocity: falling } if drop > 3",
    )]);
    let patient = block("patient(", "");
    check(&patient, "patient(10_t)", &[("100", "well")]);
    check(&patient, "patient(50_t)", &[("100", "well")]);
    check(&patient, "patient(100_t)", &[("100", "sick")]);
    check(&patient, "patient(200_t)", &[("100", "sick")]);
    check(&patient, "patient(r_t)", &[("100", "well if r < 100; sick if r >= 100")]);
    let vague = patient.replace("rₜ]", "undefinedₜ]");
    check(&vague, "patient(0_t)", &[("2", "well"), ("3", "undefined (unknown coverage)"), ("100", "undefined (unknown coverage)")]);
    check("", "(3*m/s)*(2*s)", &[("0", "6*m")]);
    check("", "3*m + 2*s", &[("0", "3*m + 2*s")]);
    check(&block("lbf:", ""), "10*lbf*s + 5*N*s", &[("0", "49.48222*N*s")]);
}

#[test]
fn v_patterns() {
    let cmp = block("below40()", "under40");
    check(&cmp, "below40(40_t)", &[("0", "1")]);
    check(&cmp, "below40(40.5_t)", &[("0", "0")]);
    check(&cmp, "under40(40_t)", &[("0", "0")]);
    check(&cmp, "under40(39.99_t)", &[("0", "1")]);
    check(&block("mode()", ""), "mode(alt(5_t)_t)", &[("5", "descent if alt(5) <= 40; cruise if alt(5) > 40")]);
    let ar = block("abs(", "");
    check(&ar, "abs(-3)", &[("0", "3")]);
    check(&ar, "abs(2/3)", &[("0", "2/3")]);
    check(&ar, "max(2, 5)", &[("0", "5")]);
    check(&ar, "min(2, 5)", &[("0", "2")]);
    check(&ar, "clamp(7, 0, 5)", &[("0", "5")]);
    check(&ar, "outside(7, 0, 5)", &[("0", "2")]);
    check(&ar, "outside(3, 0, 5)", &[("0", "0")]);
    check(&ar, "zero(0_t)", &[("0", "1")]);
    check(&ar, "zero(2_t)", &[("0", "0")]);
    let logic = format!("{ar}\n{}", block("eq(", ""));
    check(&logic, "eq(3, 3)", &[("0", "1")]);
    check(&logic, "eq(3, 4)", &[("0", "0")]);
    check(&logic, "not(1)", &[("0", "0")]);
    check(&logic, "breaks(1, 0)", &[("0", "1")]);
    check(&logic, "breaks(1, 1)", &[("0", "0")]);
    let running = format!("{}\n{}", block("xs()", ""), block("running(", ""));
    check(&running, "running(xs, 0_t)", &[("0", "3"), ("1", "4"), ("2", "8"), ("2.5", "8"), ("3", "9"), ("4", "14")]);
    assert!(reading(&running, "running(xs, 0_t)", "5").to_string().starts_with("error:"));
    let window = format!("{}\n{}\n{}\n{}", block("xs()", ""), block("running(", ""), block("total()", ""), block("window3(", ""));
    check(&window, "window3(2)", &[("2", "8")]);
    check(&window, "window3(4)", &[("4", "10")]);
    check(&block("star(", ""), "star(2, 1)", &[("1", "{ x: sx(2), y: sy(2) + 0.1 }")]);
    let turnstile = block("coin()", "turnstile");
    check(&turnstile, "turnstile(1_t, 0)", &[("1", "0"), ("2", "1"), ("3", "1"), ("4", "0"), ("5", "0")]);
    check(&block("engine_off(c)", ""), "engine_off(5)", &[("5", "engine(5) if landed <= 5; 0 if landed > 5")]);
}

#[test]
fn v_d_events() {
    let pulse = block("pulse(", "");
    check(&pulse, "pulse(2_t)", &[("1", "0"), ("2", "1"), ("3", "0")]);
    check(&pulse, "pulse(inf_t)", &[("-5", "0"), ("5", "0"), ("1000000", "0")]);
    let launch = block("launch(", "");
    check(&launch, "launch(5_t)", &[("4", "waiting"), ("5", "ignition"), ("6", "waiting"), ("7", "liftoff")]);
    check(&launch, "launch(inf_t)", &[("0", "waiting"), ("1000000", "waiting")]);
    check(&launch, "launch(a_t)", &[(
        "7",
        "waiting if a < 5; liftoff if a = 5; waiting if 5 < a < 7; ignition if a = 7; waiting if a > 7",
    )]);
}

#[test]
fn vi_the_long_form_reads_like_the_short_form() {
    let long = block("velocity(xₜ, v)", "mass(xₜ, m)");
    let short = block("ball(", "velocity: speed");
    for anchor in ["0", "-3", "2.5", "1000"] {
        for at in ["-5", "-3", "-1", "0", "1", "2", "2.5", "3", "4.5", "1002", "1003", "5000"] {
            let q = format!("ball({anchor}_t)");
            assert_eq!(reading(&long, &q, at).to_string(), reading(&short, &q, at).to_string(), "{q} at {at}");
        }
    }
}

#[test]
fn vii_c_a_value_is_a_scope_over_every_coordinate() {
    let core = block("g()", "[-inf_t => inf_t] : 9.8");
    for at in ["-inf", "-1000", "0", "2.5", "inf"] {
        check(&core, "g", &[(at, "9.8")]);
        check("g: 9.8\n", "g", &[(at, "9.8")]);
    }
}

#[test]
fn vii_g_errors_before_any_read() {
    let bounce = "bounce(x_t, v, position) {\n    [x_t => x_t + (2v/g)_t] : v*(position - x) - g*(position - x)^2/2,\n}\n";
    assert_eq!(checked("bounce.isn", bounce), text_block("error: `2v` is not a product", ""));
    let rate = "rate() {\n    [=>] : a/2v,\n}\n";
    assert_eq!(checked("rate.isn", rate), text_block("error: `a/2v` can be read two ways", ""));
    assert_eq!(checked("twice.isn", "a: 1\na: 2\n"), text_block("error: `a` is defined twice", ""));
}

#[test]
fn vii_g_every_error_code_in_the_table() {
    let examples = [
        ("syntax", "s() {\n    [=>] 1,\n}\n"),
        ("unknown-character", "f: §\n"),
        ("juxtaposition", "f: 2v\n"),
        ("ambiguous-division", "f: a/2v\n"),
        ("tagged-definition", "mark() {\n    x_t: 1,\n}\n"),
        ("arrow-in-value", "f() {\n    [0_t => 2_t] : 0.6 => 1.0,\n}\n"),
        ("defined-twice", "a: 1\na: 2\n"),
        ("duplicate-input", "f(a, a) {\n    [=>] : a,\n}\n"),
        ("scoped-entry-in-block", "s() {\n    [=>] : {\n        [0_t] : 1,\n    },\n}\n"),
    ];
    for (code, src) in examples {
        let (_, diags) = compile(src);
        assert!(diags.iter().any(|d| d.code == code), "{code}: {}", render_all(&diags, &Source::new("t.isn", src)));
    }
    let edge = "edge() {\n    [=>] : -inf + inf,\n}\n";
    assert_eq!(reading(edge, "edge", "0").to_diagnostic().unwrap().code, "read");
    let readme = readme();
    let table = readme.split("| Code | Raised by | Example |").nth(1).unwrap().split("\n\n").next().unwrap();
    let listed: Vec<&str> = table.lines().skip(2).map(|l| l.split('`').nth(1).unwrap()).collect();
    let tested: Vec<&str> = examples.iter().map(|(c, _)| *c).chain(["read"]).collect();
    assert_eq!(listed, tested, "the VII.G table lists exactly the codes tested here");
}

#[test]
fn vii_g_errors_found_by_a_read() {
    let edge = "edge() {\n    [=>] : -inf + inf,\n}\n";
    assert_eq!(report("edge.isn", edge, "edge", "0"), text_block("error: `-inf + inf` has no meaning", ""));
    let sum = format!(
        "{}\n{}\nsum() {{\n    [=>] : running(xs(t), 0_t),\n}}\n",
        ascii(&block("running(", "")),
        ascii(&block("xs()", "")),
    );
    assert_eq!(report("sum.isn", &sum, "sum", "0"), text_block("error: `f` is a number and cannot be called", ""));
}

#[test]
fn viii_f_self_reads_can_prevent_merging() {
    let self_read = format!("{}\n{}", block("pair(c)", ""), block("merged(c)", ""));
    for (at, pair, merged) in [("0.5", "8", "8"), ("1", "9", "8"), ("1.5", "8", "8")] {
        check(&self_read, &format!("pair({at})"), &[(at, pair)]);
        check(&self_read, &format!("merged({at})"), &[(at, merged)]);
    }
}

#[test]
fn viii_f_shifted_wrapper_changes_readings() {
    let shifted = block("velocity(xₜ, v)", "late(");
    let rewritten = shifted.replace("velocity(xₜ + 1ₜ, falling)", "velocity: falling");
    assert_ne!(shifted, rewritten, "the documented wrapper call must be rewritten");
    assert_eq!(reading(&shifted, "late(0ₜ)", "0.5").to_string(), "{}");
    assert_eq!(reading(&rewritten, "late(0ₜ)", "0.5").to_string(), "{ velocity: falling }");
}

#[test]
fn viii_i_the_two_counter_streams_are_the_ones_the_demos_run() {
    let streams = block("q() {", "gap_at_h");
    for example in ["two_counters_halts.isn", "two_counters_runs.isn"] {
        let path = format!("{}/examples/{example}", env!("CARGO_MANIFEST_DIR"));
        let source = std::fs::read_to_string(&path).unwrap().replace("\r\n", "\n");
        assert!(source.contains(&streams), "examples/{example} does not hold README VIII.I's streams verbatim");
    }
}

#[test]
fn xi_a_the_toolchain() {
    let isn = |args: &[&str], stdin: &str| {
        let mut child = Command::new(env!("CARGO_BIN_EXE_isn"))
            .args(args)
            .current_dir(env!("CARGO_TARGET_TMPDIR"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.take().unwrap().write_all(stdin.as_bytes()).unwrap();
        child.wait_with_output().unwrap()
    };
    let usage = isn(&[], "");
    assert_eq!(usage.status.code(), Some(2));
    assert_eq!(String::from_utf8(usage.stderr).unwrap().trim_end(), text_block("usage: isn check FILE", ""));

    let rate = "rate() {\n    [=>] : a/2v,\n}\n";
    std::fs::write(std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("rate.isn"), rate).unwrap();
    let out = isn(&["check", "rate.isn"], "");
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(String::from_utf8(out.stdout).unwrap().trim_end(), text_block("error: `a/2v` can be read two ways", ""));

    let request = json_block("{\"source\"", "signal");
    assert_eq!(request["source"], block("signal()", ""), "the request reads `signal` of II.B");
    let response = json_block("{", "\"isn_json\"");
    let req: Request = serde_json::from_value(request.clone()).unwrap();
    assert_eq!(serde_json::to_value(respond(&req)).unwrap(), response);
    let out = isn(&["json"], &request.to_string());
    assert_eq!(out.status.code(), Some(0));
    assert_eq!(serde_json::from_slice::<serde_json::Value>(&out.stdout).unwrap(), response);
}

#[test]
fn xi_b_visn() {
    let view = block("mint:", "ball_view(");
    for (at, expected) in [
        ("1", "{ mark: dot, y: height(1), fill: { r: 0.6, g: 1, b: 0.8 } }"),
        ("2", "{ mark: dot, y: height(2), fill: { r: 1, g: 0, b: 0 } }"),
        ("3", "{ mark: dot, y: height(3), fill: { r: 0.6, g: 1, b: 0.8 } }"),
    ] {
        check(&view, &format!("ball_view(0_t, {at})"), &[(at, expected)]);
    }
}

#[test]
fn roadmap_direction_left_to_the_budget() {
    let s = "s(a_t) {\n    [a_t + 1_t =>] : s(a_t - 1_t),\n    [a_t + 2_t] : 1,\n}\n";
    check(s, "s(0_t)", &[("1", "1"), ("2", "1")]);
    assert!(matches!(reading(s, "s(0_t)", "3"), Reading::Unfinished { .. }));
}

#[test]
fn roadmap_blocks_after_a_plain_value() {
    check("s() {\n    [=>] : {a: 1},\n    [0_t =>] : 0,\n    [1_t =>] : {b: 2},\n}\n", "s", &[("1", "{ b: 2 }"), ("0", "0"), ("-1", "{ a: 1 }")]);
}

#[test]
fn ii_f_floor_native() {
    check("", "floor(7/3)", &[("0", "2")]);
    check("", "floor(-7/3)", &[("0", "-3")]);

    let expected = format!("1{}", "0".repeat(100));
    check("", "floor(10^100 + 1/3)", &[("0", &expected)]);
    check("", "floor(sqrt(4))", &[("0", "≈2")]);
    check("", "floor(inf)", &[("0", "∞")]);
    check("", "floor(-inf)", &[("0", "-∞")]);
}

#[test]
fn iii_d_5_bounce_example_matches_readme() {
    assert_eq!(
        include_str!("../examples/bounce.isn").replace("\r\n", "\n"),
        block("g: 9.8", "bounce(")
    );
}
