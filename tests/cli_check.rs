use std::fs::{self, OpenOptions};
use std::io::Write;
use std::process::Command;

#[test]
fn check_reports_warnings_without_failing_and_rejects_errors() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("target")
        .join(format!("cli_check_{}.isn", std::process::id()));
    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&path)
        .unwrap();
    file.write_all(b"falling: -9.8\ns() { [=>] : fallng, }\n")
        .unwrap();
    drop(file);
    let run = || {
        Command::new(env!("CARGO_BIN_EXE_isn"))
            .arg("check")
            .arg(&path)
            .output()
            .unwrap()
    };
    let warning = run();
    fs::write(&path, "falling: -9.8\ns() { [=>] : fallng\n").unwrap();
    let malformed = run();
    fs::write(&path, "x: 1\nx: 2\n").unwrap();
    let error = run();
    fs::write(&path, "x: 1\n").unwrap();
    let clean = run();
    fs::remove_file(&path).unwrap();
    let missing = run();

    assert_eq!(warning.status.code(), Some(0));
    let output = String::from_utf8_lossy(&warning.stdout);
    assert!(output.contains("warning") && output.contains("fallng"), "{output}");
    for output in [malformed, error] {
        assert_eq!(output.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&output.stdout).contains("error"));
    }
    assert_eq!(clean.status.code(), Some(0));
    assert!(clean.stdout.is_empty());
    assert_eq!(missing.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&missing.stderr).contains("cannot read"));
}
