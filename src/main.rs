use isn::diag::{Source, render_all};
use isn::parse::parse;
use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (Some(cmd), Some(path)) = (args.first(), args.get(1)) else {
        eprintln!("usage: isn check FILE");
        return ExitCode::from(2);
    };
    if cmd != "check" {
        eprintln!("unknown command `{cmd}`");
        return ExitCode::from(2);
    }
    let text = match std::fs::read_to_string(path) {
        // A byte-order mark is an encoding artifact, not source.
        Ok(t) if t.starts_with('\u{feff}') => t['\u{feff}'.len_utf8()..].to_owned(),
        Ok(t) => t,
        Err(e) => {
            eprintln!("cannot read {path}: {e}");
            return ExitCode::from(2);
        }
    };
    let parsed = parse(&text);
    if parsed.diags.is_empty() {
        return ExitCode::SUCCESS;
    }
    println!("{}", render_all(&parsed.diags, &Source::new(path, &text)));
    ExitCode::from(1)
}
