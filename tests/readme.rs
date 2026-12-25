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

/// Every ```text block, with the README line of its first line.
pub fn text_blocks(readme: &str) -> Vec<Block> {
    let mut out = Vec::new();
    let mut cur: Option<Block> = None;
    for (i, line) in readme.lines().enumerate() {
        match &mut cur {
            None if line.trim_start() == "```text" => cur = Some(Block { line: i + 2, text: String::new() }),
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

/// Blocks that are not ISN programs: the grammar, the read algorithm in pseudo-code, and checker output.
fn is_program(b: &Block) -> bool {
    let first = b.text.trim_start();
    !["/*", "read(", "error:", "warning:", "hint:", "info:"].iter().any(|p| first.starts_with(p))
}

#[test]
fn every_program_in_the_readme_parses() {
    let readme = readme();
    let mut failures = String::new();
    let mut count = 0;
    for b in text_blocks(&readme).iter().filter(|b| is_program(b)) {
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

// ---- readings ----

use isn::desugar::{compile, lower_value};
use isn::num::Num;
use isn::parse::parse_value;
use isn::read::{Reading, line_of, read};

/// The README block whose first line starts with `first` and which contains `has`.
fn block(first: &str, has: &str) -> String {
    let readme = readme();
    let found: Vec<Block> = text_blocks(&readme)
        .into_iter()
        .filter(|b| b.text.lines().next().is_some_and(|l| l.starts_with(first)) && b.text.contains(has))
        .collect();
    assert_eq!(found.len(), 1, "expected one README block starting `{first}` containing `{has}`");
    found.into_iter().next().unwrap().text
}

fn reading(src: &str, query: &str, at: &str) -> Reading {
    let (prog, diags) = compile(src);
    assert!(diags.is_empty(), "{}", render_all(&diags, &Source::new("fixture", src)));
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
    let b = block("boost()", "");
    check(&b, "boost", &[("-1", "2"), ("0", "20"), ("0.5", "20"), ("1", "20"), ("2", "2")]);
    check("a() {\n    [=>] : a(t) + 1,\n}\n", "a", &[("0", "error: `a` reads itself at the coordinate it is defining")]);
}

#[test]
fn ii_d_undefined_and_the_catcher() {
    let sensor = block("sensor()", "");
    check(&sensor, "sensor", &[("2", "24"), ("3", "undefined"), ("3.5", "undefined"), ("4", "undefined"), ("5", "30")]);
    let both = format!("{sensor}\n{}", block("yaw()", ""));
    check(&both, "yaw(sensor(t)_t)", &[("2", "12"), ("3.5", "hold"), ("5", "30")]);
    let without = both.replace("    [undefinedₜ] : hold,\n", "");
    assert_ne!(without, both);
    let r = reading(&without, "yaw(sensor(t)_t)", "3.5");
    assert!(matches!(r, Reading::Undefined { from } if without[from.start..from.end] == *"undefined"), "{r}");
    let r = reading(&both.replace("[undefinedₜ] : hold,", "[undefinedₜ] : hold,\n    [⇒] : 0,"), "yaw(sensor(t)_t)", "3.5");
    assert_eq!(r.to_string(), "hold", "a fallback written after the catcher still cannot catch");
}

#[test]
fn ii_d_an_undefined_endpoint() {
    let ramp = block("ramp()", "");
    check(&ramp, "ramp", &[("3", "undefined (unknown coverage)"), ("5", "undefined (unknown coverage)"), ("6", "0")]);
}

#[test]
fn ii_e_nesting() {
    let late = block("velocity(xₜ, v)", "late(");
    check(&late, "late(0_t)", &[("0.5", "{}"), ("1.5", "{ velocity: falling }"), ("3", "no value")]);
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
}

#[test]
fn iii_c_cycles_and_totals() {
    let light = block("light(", "");
    check(&light, "light(0_t)", &[("0", "green"), ("31", "yellow"), ("59", "red"), ("60", "green"), ("1000", "red")]);
    let total = format!("{}\n{}", block("xs()", ""), block("total()", ""));
    check(&total, "total", &[("0", "3"), ("1", "4"), ("2", "8"), ("3", "9"), ("4", "14")]);
    let r = reading(&total, "total", "5");
    assert!(r.to_string().starts_with("error: `xs(t)` has no value here"), "{r}");
}

#[test]
fn iii_d_what_never_finishes() {
    let m = "m() {\n    [0_t =>] : m(t - 1_t) + 1,\n}\n";
    assert!(reading(m, "m", "0").to_string().starts_with("error: `m(t - 1_t)` has no value here"));
    let drop = block("g: 9.8", "bounce(");
    check(&drop, "drop", &[
        ("0.5", "3.675"),
        ("1.5", "1.225"),
        ("2.25", "0.30625"),
        ("2.9", "0.00459375"),
        ("2.999", "8967/81920000000"),
        ("3", "0"),
        ("10", "0"),
    ]);
    let no_rest = drop.replace("    [3ₜ ⇒] : 0,\n", "");
    assert_ne!(no_rest, drop);
    assert!(matches!(reading(&no_rest, "drop", "3"), Reading::Unfinished { .. }));
}

#[test]
fn iv_free_names_and_units() {
    let ball = format!("{}\n{}", block("ball(", "velocity: speed"), block("falling:", ""));
    check(&ball, "ball(0_t)", &[
        ("1", "{ velocity: -9.8 }"),
        ("1.5", "{ velocity: -14.7 }"),
        ("2", "{ velocity: 0, mass: empty }"),
        ("3", "{ velocity: speed, mass: empty }"),
    ]);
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
    check(&block("mode()", ""), "mode(alt(t)_t)", &[("5", "descent if alt(5) <= 40; cruise if alt(5) > 40")]);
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
    let pulse = block("pulse(", "");
    check(&pulse, "pulse(2_t)", &[("2", "1"), ("3", "0")]);
    check(&pulse, "pulse(inf_t)", &[("5", "0"), ("1000000", "0")]);
    let running = format!("{}\n{}", block("xs()", ""), block("running(", ""));
    check(&running, "running(xs, 0_t)", &[("0", "3"), ("1", "4"), ("2", "8"), ("2.5", "8"), ("3", "9"), ("4", "14")]);
    assert!(reading(&running, "running(xs, 0_t)", "5").to_string().starts_with("error:"));
    let window = format!("{}\n{}\n{}", block("xs()", ""), block("total()", ""), block("window3()", ""));
    check(&window, "window3", &[("2", "8"), ("4", "10")]);
    check(&block("star(", ""), "star(2)", &[("1", "{ x: sx(2), y: sy(2) + 0.1 }")]);
    let turnstile = block("coin()", "turnstile");
    check(&turnstile, "turnstile", &[("1", "0"), ("2", "1"), ("3", "1"), ("4", "0"), ("5", "0")]);
    check(&block("engine_off()", ""), "engine_off", &[("5", "engine(5) if landed <= 5; 0 if landed > 5")]);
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
fn roadmap_a_cycle_through_two_streams_is_unfinished() {
    let src = "a() {\n    [=>] : b(t + 1_t),\n}\n\nb() {\n    [=>] : a(t + 1_t),\n}\n";
    assert!(matches!(reading(src, "a", "0"), Reading::Unfinished { .. }));
    let same = "p() {\n    [=>] : q(t),\n}\n\nq() {\n    [=>] : p(t),\n}\n";
    assert!(reading(same, "p", "0").to_string().starts_with("error: a loop at one coordinate"));
}
