use std::path::Path;
use std::process::{Command, Output};
use std::fs;

fn run(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_isn"))
        .args(args)
        .output()
        .unwrap()
}

fn example() -> String {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples")
        .join("collatz.isn")
        .to_string_lossy()
        .into_owned()
}

fn streams() -> String {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("stdlib")
        .join("streams.isn")
        .to_string_lossy()
        .into_owned()
}

fn running_machine() -> String {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples")
        .join("two_counters_runs.isn")
        .to_string_lossy()
        .into_owned()
}

#[test]
fn read_evaluates_the_query_and_reports_source_provenance() {
    let path = example();
    let output = run(&["read", &path, "collatz(2)", "--at", "0"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(stdout.starts_with("1\n"), "{stdout}");
    assert!(stdout.contains(&format!("from {path}:14:")), "{stdout}");

    let budgeted = run(&["read", &path, "collatz(2)", "--at", "0", "--budget", "20"]);
    assert!(
        budgeted.status.success(),
        "{}",
        String::from_utf8_lossy(&budgeted.stderr)
    );
    assert!(String::from_utf8_lossy(&budgeted.stdout).starts_with("1\n"));
}

#[test]
fn bind_supplies_a_free_name_and_is_identified_as_provenance() {
    let path = example();
    let output = run(&["read", &path, "speed", "--at", "0", "--bind", "speed=3/2"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(stdout.starts_with("1.5\n"), "{stdout}");
    assert!(stdout.contains("value from --bind speed=3/2"), "{stdout}");

    let derived = run(&["read", &path, "speed + 1", "--at", "0", "--bind", "speed=2"]);
    assert!(
        derived.status.success(),
        "{}",
        String::from_utf8_lossy(&derived.stderr)
    );
    let stdout = String::from_utf8(derived.stdout).unwrap();
    assert!(stdout.starts_with("3\n"), "{stdout}");
    assert!(!stdout.contains(" from "), "{stdout}");
}

#[test]
fn read_rejects_malformed_and_shadowing_bindings() {
    let path = example();
    let malformed = run(&[
        "read",
        &path,
        "speed",
        "--at",
        "0",
        "--bind",
        "not-a-binding",
    ]);
    assert_eq!(malformed.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&malformed.stderr).contains("expected NAME=VALUE"));

    let missing_at = run(&["read", &path, "speed"]);
    assert_eq!(missing_at.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&missing_at.stderr).contains("requires `--at T`"));

    let invalid_query = run(&["read", &path, "speed +", "--at", "0"]);
    assert_eq!(invalid_query.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&invalid_query.stderr).contains("query:"));

    let shadowing = run(&["read", &path, "odd(3)", "--at", "0", "--bind", "odd=2"]);
    assert_eq!(shadowing.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&shadowing.stderr).contains("already defined"));
}

#[test]
fn bind_rejects_source_injection_duplicates_and_invalid_names() {
    let path = example();
    let injected_name = run(&["read", &path, "odd", "--at", "0", "--bind", "odd: 1\nnew=2"]);
    assert_eq!(injected_name.status.code(), Some(2));
    assert!(injected_name.stdout.is_empty());
    assert!(String::from_utf8_lossy(&injected_name.stderr).contains("one simple ISN name"));

    let injected_value = run(&[
        "read",
        &path,
        "speed",
        "--at",
        "0",
        "--bind",
        "speed=1\nnew: 2",
    ]);
    assert_eq!(injected_value.status.code(), Some(2));
    assert!(injected_value.stdout.is_empty());

    let duplicate = run(&[
        "read", &path, "speed", "--at", "0", "--bind", "speed=1", "--bind", "speed=2",
    ]);
    assert_eq!(duplicate.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&duplicate.stderr).contains("duplicate --bind"));

    let binding = "bad name=1";
    let invalid = run(&["read", &path, "speed", "--at", "0", "--bind", binding]);
    assert_eq!(invalid.status.code(), Some(2), "{binding}");
    assert!(invalid.stdout.is_empty(), "{binding}");

    let ordinary_t = run(&["read", &path, "t", "--at", "9", "--bind", "t=1"]);
    assert!(ordinary_t.status.success());
    assert!(String::from_utf8_lossy(&ordinary_t.stdout).starts_with("1\n"));
}

#[test]
fn errors_nested_in_cases_or_blocks_fail() {
    let path = streams();
    let cases = run(&["read", &path, "running(2,a_t)", "--at", "0"]);
    assert_eq!(cases.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&cases.stdout).contains("if a <= 0"));
    assert!(String::from_utf8_lossy(&cases.stderr).contains("error: `f` is a number"));

    let direct_block = run(&["read", &example(), "{ bad: 1/0 }", "--at", "0"]);
    assert_eq!(direct_block.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&direct_block.stderr).contains("error:"));

    let block = run(&["read", &path, "{ bad: running(2,a_t) }", "--at", "0"]);
    assert_eq!(block.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&block.stderr).contains("error: `f` is a number"));
}

#[test]
fn explicit_budget_can_report_unfinished_without_turning_it_into_an_error() {
    let path = running_machine();
    for budget in ["0", "5"] {
        let output = run(&["read", &path, "halt_step", "--at", "0", "--budget", budget]);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(String::from_utf8_lossy(&output.stdout).starts_with("unfinished after "));
    }
}

#[test]
fn budget_requires_one_nonnegative_integer() {
    let path = example();
    let missing = run(&["read", &path, "collatz(2)", "--at", "0", "--budget"]);
    assert_eq!(missing.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&missing.stderr).contains("needs a nonnegative integer"));

    let duplicate = run(&[
        "read",
        &path,
        "collatz(2)",
        "--at",
        "0",
        "--budget",
        "1",
        "--budget",
        "2",
    ]);
    assert_eq!(duplicate.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&duplicate.stderr).contains("may be given only once"));

    for value in ["-1", "+1", "1.5", "18446744073709551616"] {
        let invalid = run(&["read", &path, "collatz(2)", "--at", "0", "--budget", value]);
        assert_eq!(invalid.status.code(), Some(2), "{value}");
        assert!(invalid.stdout.is_empty(), "{value}");
    }

}

#[test]
fn warning_does_not_prevent_a_symbolic_read() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("target")
        .join("likely_typos.isn");
    fs::write(
        &path,
        "falling: -9.8\ns() {\n [=>] : fallng,\n}\n",
    )
    .unwrap();
    let path_text = path.to_string_lossy().into_owned();
    let output = run(&["read", &path_text, "s", "--at", "0"]);
    fs::remove_file(&path).ok();

    assert!(output.status.success());
    assert!(String::from_utf8_lossy(&output.stdout).starts_with("fallng\n"));
    assert!(String::from_utf8_lossy(&output.stderr).contains("fallng"));
}
