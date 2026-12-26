# Exact and approximate reads

Run from the repository root, offline:

```powershell
cargo test --offline --locked --test rational_vs_float
cargo run --release --offline --locked --example rational_vs_float -- 10000 3
rustc --version --verbose
cargo --version
Get-CimInstance Win32_Processor | Select-Object -ExpandProperty Name
Get-CimInstance Win32_OperatingSystem | Select-Object Caption, Version
```

The model takes an ordinary anchor input, `sample(anchorₜ)`, and uses it in the
arithmetic. Each query passes the anchor explicitly: exact rational arguments
and approximate `sqrt`-seeded arguments for −1, 1/2, 1 and 2. The anchors have
the same f64 values; the external coordinate passed to `Query::read` is
independent of that input.

Approximate-anchor seeding by `sqrt` happens inside each approximate query
read, so it is included in the approximate timing. Query setup and exact
coordinate construction are excluded. Each timed read includes the interpreter,
mixed-operation conversions, and construction of the public reading, including
its number's display and float. This is an end-to-end comparison of these
specific queries, not an isolated arithmetic speed ratio.

The focused tests verify equivalent exact and approximate inputs, exact rational
answers, approximate flags, an independently evaluated f64 expression, and
division by zero for both representations. Results are not performance
thresholds.

## Historical observation

The following timings were collected on 2026-12-25 with the **previous
implicit-coordinate version** of this example. They are retained for history
only and are not comparable to timings from the explicit-anchor version above:

Windows 11 Home 10.0.26300, x86_64, Intel Core i5-8400T 1.70 GHz, rustc 1.99.1
(58cf8f9c3 2026-10-13), LLVM 23.1.1, Cargo 1.99.1 (5f94df478 2026-08-27);
40,000 reads per mode per round across the four anchors (10,000 per anchor):

| Round | Exact ms | Approximate ms |
|---|---:|---:|
| 1 | 2750.934 | 1416.525 |
| 2 | 2224.683 | 1370.411 |
| 3 | 2012.739 | 1390.518 |

Order alternated each round; other work was running in the shared environment.
These were observed elapsed times, not thresholds. The earlier run printed
exact and approximate outputs for each coordinate. Its successful focused test
reported 2 passed in 0.07 s (3.622 s command wall time, including Cargo
startup/locking). An earlier build attempt failed while a concurrent edit to
`src/main.rs` caused E0505; the retry succeeded. The release benchmark built
in 19.28 s and the whole command took 33.630 s. Disk free went from
approximately 15.92 GB at the start to 15.67 GB after the measured runs; no
target cleanup was performed.
