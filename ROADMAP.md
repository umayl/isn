**Author:** Oladapo Oyelaja  
**Date:** 24 December 2026

# Roadmap

ISN is specified in the [README](README.md), and its grammar in [isn.ebnf](isn.ebnf). This roadmap tracks how the specification becomes four working repositories, each depending only on the ones before it:

| Repository | Holds | Builds on |
| --- | --- | --- |
| `umayl/isn` | the specification, the grammar, the reference implementation (a Rust library and command-line tool) and the proofs | nothing |
| `umayl/visn` | VISN, a visual vocabulary written in ISN's own syntax, and the code that turns a description into a scene | `isn` |
| `umayl/isn-workbench` | the workbench, a Flutter application for desktop and the web over the Rust cores | `isn`, `visn` |
| `umayl/vscode-isn` | the Visual Studio Code extension: grammar and language-server client | `isn` |

An item is checked only when it is implemented **and** a test reproduces the behaviour the specification describes.

Bare `t` no longer means the reading coordinate. Examples, demonstrations and solver tests that relied on that behavior need reconsideration; no replacement notation has been decided.

## Contents

- [I. ISN reference implementation](#i-isn-reference-implementation): [parse](#ia-parse) · [read](#ib-read) · [check](#ic-check) · [queries](#id-queries) · [standard library](#ie-standard-library-written-in-isn) · [command line](#if-command-line) · [the README as a test suite](#ig-the-readme-as-a-test-suite) · [harder demonstrations](#ih-harder-demonstrations) · [libraries and solvers](#ii-libraries-and-solvers)
- [II. Benchmarks](#ii-benchmarks)
- [III. VISN](#iii-visn)
- [IV. Workbench](#iv-workbench)
- [V. Editor support](#v-editor-support)
- [VI. Proofs](#vi-proofs)
- [VII. Open questions](#vii-open-questions)

## I. ISN reference implementation

### I.A. Parse

- [x] Grammar in W3C EBNF: [isn.ebnf](isn.ebnf)
- [x] A test that README section VII.B shows exactly the text of `isn.ebnf`
- [ ] `isn.ebnf` agrees with the lexer and the parser, with a test per case. It states the layout rule instead of "whitespace between any two tokens"; it makes a bare `_t` and every `ₜ` a tag, while `_t` inside a name is part of it (`max_temp`), so `aₜb` is an error; it covers superscript powers (`3²`); and a space before a tag is allowed everywhere, as whitespace is free. These cases are covered in `tests/grammar.rs`; full grammar parity remains to be established.
- [ ] Lexer for ASCII and Unicode spellings (`=>`/`⇒`, `_t`/`ₜ`, `inf`/`∞`, `*`/`·`, `-`/`−`, `^2`/`²`), with source offsets for every token
- [ ] Repeated `_t` split off as tags; no name ending in `_t`
- [ ] Layout rules: a line break ends a top-level binding outside brackets; `(` at the start of a line never begins a call
- [ ] `//` line comments (provisional)
- [ ] Parser with error recovery, so one mistake does not hide the rest of the file
- [ ] Desugaring to the core, one rule per row of README VII.C
- [ ] Static rules: block values hold only keyed entries; definition names take no subscript; `⇒` belongs in scopes, not values; no juxtaposition
- [ ] Formatter that normalizes spelling to canonical ASCII, or to the Unicode display

### I.B. Read

- [ ] Exact rational numbers and ±∞; meaningless results (`-inf + inf`, `1/0`, provisionally `0*inf`) as errors; approximate natives (`exp`, `sin`, `cos`, `sqrt`) labelled as approximate. [src/num.rs](src/num.rs) has focused tests; comprehensive coverage remains.
- [x] Every finite exact value converts directly to its nearest IEEE-754 binary64 value with a single rounding, including subnormals.
- [ ] The same approximate readings on every platform. `exp`, `sin`, `cos` and `^` on approximate values should come from one correctly rounded library compiled into the core, not from the platform's, whose precision Rust leaves unspecified
- [x] Scopes, omitted ends and clipping by the parent
- [x] Later wins, per key, with provenance for every value
- [x] Same-coordinate self-reads see only the entries above (`boost`)
- [x] Visibility per stream, not per file: a stream may call one defined below it
- [x] Nesting: children read at the parent's coordinate and clipped by its scope
- [x] Calls, anchors, shifted self-calls and streams passed by name
- [x] Free names kept as symbols; partial binding
- [x] A free name passed to an input that the stream calls stays a symbolic call, as it does when called directly; calling a known number, such as a numeric reading of `xs(0ₜ)`, remains an error. Tested by `roadmap_free_method_matches_direct_call`, `free_callable_survives_nested_inputs_and_keeps_its_name` and `known_numbers_still_cannot_be_called`
- [x] Units as free names: products cancel, bindings convert, unlike sums stay symbolic
- [x] `undefined` as a declaration that claims its scope by order
- [x] `[undefinedₜ]` catches a coordinate with no value; `[⇒]` never does
- [x] An undefined endpoint makes readings inside its possible reach `undefined`, with the endpoint as provenance
- [x] A value that is only a read passes *no value* through; arithmetic on *no value* is an error naming the gap
- [x] Reject `⇒` inside values; `progress` is an ordinary name
- [ ] Memoized reads, loop detection at one coordinate, and a host-supplied step budget that reports *unfinished*
- [ ] The budget counts the work of exact arithmetic as well as steps, so that it bounds time. Each step of exact Newton for √2 doubles the digits. With a budget of 45 steps the read reports *unfinished* in 0.2 s; with 54 it takes 12.7 s; with 60 it has not finished after 90 s
- [ ] A step defined in README VII.D that does not depend on how the memo is keyed or shared. Then sharing the memo across the cases of a split, across coordinates or across edits changes no budgeted outcome. The former implicit-`t` benchmark needs an explicit-coordinate replacement; no current measurement is established.
- [ ] The winner among entries with literal endpoints found by binary search over sorted boundaries and the highest set bit of a membership mask. The scan stays for endpoints that read, are approximate or hold free names. This uses the same boundary table as the line sweep in [I.C](#ic-check)
- [ ] Anchor recursion whose value is only a call (`euler`, `bounce`) read from a work list instead of the call stack. Each level keeps its memo entry, step and provenance. Depth is then bounded by memory on every target, including WebAssembly, and the hand-picked stack sizes go
- [ ] Long arithmetic chains stored flat and folded left to right, without changing the order of operations, readings, spans or read steps. Guard true expression nesting in native builds and drop expressions iteratively. On the web, handle nested expressions with an explicit work list; the anchor-call work list alone does not cover expression nesting. No depth cap
- [ ] Memo hits that share a reading instead of copying it
- [x] Six outcomes, as in README VII.D: value, gap, `undefined`, unknown coverage, error, unfinished

### I.C. Check

- [ ] Errors: parse failures, `2v` and `a/2v`, `xₜ: 1`, calling a number, self-calls moving away from their base, same-coordinate reads with nothing above, meaningless arithmetic, a value passed where a stream is read
- [ ] Warnings: never-wins entries (per key); gaps after a stream starts and a missing terminal sink, for streams containing a span only (points-only lists exempt); likely typos of defined names; `undefined` as a literal endpoint; redundant tags; unlike units added
- [ ] Hints, each offered only when its rewrite provably changes no reading: `[xₜ ⇒ xₜ + ∞ₜ]` for finite anchors, `[-∞ₜ ⇒ ∞ₜ]`, `[aₜ ⇒ aₜ]`, wrapper streams that are only constants, merging adjacent equal entries
- [ ] Negative tests: no wrapper hint for `velocity(xₜ + 1ₜ, falling)` (it reads `{}` at x + 0.5); no merge hint for the self-read counterexample in README VIII.F (9 against 8); no point hint for `[undefinedₜ ⇒ undefinedₜ]`, which is not the catcher `[undefinedₜ]`
- [ ] Direction errors only when no later entry covers part of the recursive scope: `s(a_t){[a_t+1_t=>]:s(a_t-1_t), [a_t+2_t]:1}` reports no error, reads 1 at a + 1 (through one self-call) and at a + 2, and ends as *unfinished* at a + 3
- [x] Block merging after a plain value: `[=>]:{a:1}, [0_t=>]:0, [1_t=>]:{b:2}` reads `{b:2}` at 1, not `{a:1, b:2}`
- [x] A chain through two streams with shifted anchors ends as *unfinished* under the step budget, not as an error. README III.D.4 tests both an endless chain and one with a reachable base.
- [ ] Info: free inputs; *behind* and *ahead* labels on shifted calls
- [ ] Profiles that only reject or raise severity: `strict`, `requirements` (overlapping conflicting outputs are errors), `flight` (bounded look-back, every free name bound)
- [ ] Exact checks by line sweep for constant and same-anchor endpoints; conditions on inputs otherwise
- [ ] Quick fixes for every diagnostic that has one
- [ ] Output in the format of README VII.G, and as JSON

### I.D. Queries

- [x] read: value and winning line
- [ ] upflow: the dependency tree of a reading (README VII.D, `total` at 2)
- [ ] downflow: every reading that depends on a line
- [ ] read span: which coordinates of one stream another reads, tested on the Mars Polar Lander model (README VII.F)
- [ ] inverse: where a stream takes a value
- [ ] coverage: where a stream has a value
- [ ] ever / never, with three outcomes: proven never, found (with coordinate and provenance), unproven (with the range checked)

### I.E. Standard library, written in ISN

- [x] `abs`, `min`, `max`, `clamp`, `outside`, `zero` in [`arithmetic.isn`](stdlib/arithmetic.isn), tested in `tests/arithmetic_stdlib.rs`. Infinite inputs remain subject to the indeterminate arithmetic described in the library.
- [x] `eq`, `not`, `breaks`; *and* and *or* as arithmetic. Tested by `equality_reads_exactly_at_equal_rational_values` and `not_breaks_and_or_match_their_boolean_arithmetic`
- [x] `pulse`, `running`. Tested by `pulse_is_a_point_including_fractional_and_infinite_anchors`, `running_samples_at_anchors_and_changes_at_each_integer_step` and `running_keeps_free_stream_calls_and_rejects_non_streams`
- [x] Comparison streams in the style of `below40` and `under40`. [`comparisons.isn`](stdlib/comparisons.isn) compares the current coordinate with a caller-supplied bound; tested on rational and infinite boundaries and free bounds in `tests/comparisons_stdlib.rs`.

### I.F. Command line

- [x] `isn check FILE` for diagnostics
- [ ] `isn read FILE EXPR --at T [--bind NAME=VALUE]` for readings with provenance. The command prints available winning sources and supports an explicit `--budget`, but composite expressions do not yet show their dependency tree.
- [ ] `isn query FILE ...` for the queries in I.D
- [x] JSON output for editors and the workbench: `isn json`, in the shape of [docs/json.md](docs/json.md)

### I.G. The README as a test suite

Each reading in the README becomes a test, so the document cannot drift from the implementation:

- [x] I: the ball and its provenance column
- [ ] II: `signal`; the per-key table; `boost`; `sensor`, `yaw` and `ramp`; `late`; exact `0.1 + 0.2`; operator precedence (`-x²`, `2^3^2`)
- [ ] III: reading behind and ahead; the recurrence `x`; the direction table; `light`; `total` and its error at 5; the same-coordinate loop; the missing base; `drop` and `bounce`, with and without the rest scope
- [ ] IV: free names and partial binding; the split on `drop`; `patient`; units, including `lbf`
- [ ] V: every pattern, on exact boundaries
- [ ] VI: the long and short ball read the same at every coordinate; each hint row
- [ ] VII: every diagnostic in VII.G, reproduced exactly; the six outcomes in VII.D; the trace tree; the read span in VII.F
- [ ] VIII: the counterexamples in F; the construction in H; a small machine through the construction in I

### I.H. Harder demonstrations

Each of these was explored in a throwaway harness during design. The claims they support enter the README as results only once the reference implementation reproduces them:

- [x] The two-counter construction of README VIII.I, run on a machine that halts and one that does not: [examples/two_counters_halts.isn](examples/two_counters_halts.isn), [examples/two_counters_runs.isn](examples/two_counters_runs.isn). Tested by `two_counters_halting_machine` and `two_counters_machine_that_runs` in tests/demos.rs
- [ ] A Collatz probe checked up to a horizon, reported as *unproven* beyond it (by the test, until the *ever / never* query of README VII.F exists): [examples/collatz.isn](examples/collatz.isn). Tested by `collatz_every_start_up_to_the_horizon_reaches_one`
- [ ] Requirements monitors for NASA's FRET finite-state-machine case study, compared against FRET's own formulas: [examples/fret_fsm.isn](examples/fret_fsm.isn). Tested by `fret_fsm_conditions_agree_with_fret`, `fret_fsm_timings_agree_with_fret` and `fret_fsm_monitors_agree_with_fret_on_every_short_trace`
- [ ] A static check for conflicting requirements from scope endpoints alone

### I.I. Libraries and solvers

The core never solves ([README III.D](README.md#iiid-what-never-finishes), [X](README.md#x-known-limitations)). A solver is an ordinary stream that takes the rate law as an input, as `running` takes a stream. Euler and midpoint accept the position explicitly; `newton` and `bisect` take explicit iteration counts.

- [x] `euler` and `midpoint` in the standard library, with explicit step width and position; no solver supplies a default
- [x] `newton` and `bisect` in the standard library, for the same-instant feedback the core rejects. The caller supplies the residual, iteration count and, for Newton, derivative; residuals use an explicit estimate input. [`root_solvers.isn`](stdlib/root_solvers.isn) checks bisection brackets; continuity remains the caller's responsibility. Tested in `tests/root_solvers_stdlib.rs`.
- [x] `floor` as an exact native, and `snap(x, q) = floor(x/q)·q` in the standard library, so that a solver can stop its fractions from growing. The caller writes the grid `q`; for exact rational inputs, readings stay exact and identical on every platform and under any compiler, and the result's reduced denominator divides that of `q`. Tested in `tests/snap.rs`. Earlier measurements without snapping found 200,686 characters after 18 Newton steps for √2 (17.8 s), and 6,783 after 1,024 Euler steps.
- [ ] The solver is chosen in the program: as an input, `simulate(euler, 1/4)`, or as a free name that stays symbolic until a definition or an import binds it. A binding from project settings or `--bind` shows on the trail and travels with a shared study; nothing outside the program changes a reading ([README VII.H](README.md#viih-profiles))
- [ ] A solver's readings name it and its step width through provenance (*via `euler`, h = 1/4*). The core reads 2401/4096 exactly and cannot know that the stream approximates a rate law, so the label comes from the call, not from the number
- [ ] Imports by GitHub owner, repository, path and pinned commit, kept as a local copy, as installed views are. A project manifest lists them, so ISN gains no import syntax; the manifest travels with a shared study and its imports show on the trail. Spans name the file they come from, so provenance and stepping cross the import
- [ ] Two imports that define the same stream stack as layers in manifest order ([README VIII.E](README.md#viiie-layers)): the later one wins only where it covers, and the checker warns wherever an import's entries are overridden. Definitions with different inputs are still `defined-twice`, as two definitions in one file are
- [ ] Imported code is ISN only. A native solver would bypass provenance, stepping and the diff tests. ISN can do no I/O, so once the budget bounds time ([I.B](#ib-read)), an import needs no trust
- [ ] Measure solver scaling again with explicit position inputs. Earlier measurements included enclosing scopes in memo keys and do not establish the performance of the current reader.

## II. Benchmarks

Benchmarks start once the core reads and checks, and their results go into the README's benchmarks section. Until then the README makes no claim about speed.

- [ ] Read throughput, cold and memoized. [`read_throughput`](examples/read_throughput.rs) measures cold reads and a separate expression with an intra-read memo hit; it is not an isolated cache-cost comparison. Cross-read memo reuse is not implemented.
- [ ] Check time against the number of entries, confirming O(n log n) for the line sweep. [`check_scaling`](examples/check_scaling.rs) measures the current interval-tree check on disjoint and paired entries; it does not measure the proposed line sweep or prove its complexity.
- [ ] Exact rationals against floating point on the same descriptions. [`rational_vs_float`](examples/rational_vs_float.md) measures exact and approximate explicit inputs; the approximate case includes native seeding, mixed arithmetic and conversions, not a pure floating-point mode.
- [ ] The same descriptions written in established tools
- [ ] Parallel reads with no hand-picked thresholds. Every case split and coordinate sweep is offered to the scheduler, and each is measured against one thread on the README, on case splits and on sweeps
- [ ] Memory as well as time: the peak memory of `euler` at 256 to 4,096 steps, seeded exactly and approximately, before and after clipping per instance
- [ ] Where read time goes (memo lookups, copying readings, big-number arithmetic, expression evaluation), measured before any compiled path is built
- [ ] A compiled path, built only if expression evaluation dominates, and first as closures over the program's tables, which runs on every target. It must give every reading, `exact` flag, float, provenance span and step count the interpreter gives, and is checked against the interpreter on every test program. Fused multiply-add is excluded, because it changes approximate readings and WebAssembly has no deterministic one

Design-time harness notes, recorded so they can be checked, not claimed. A bit-plane layout stepped about 6.98 G ticks/s on one thread, against 0.197 G for a structure-of-arrays `f64` layout. A closed-form jump read `u(1e18)` in about 0.0003 ms.

## III. VISN

In `umayl/visn`. The tests named below are in its `tests/visn.rs` and `tests/scene.rs`.

- [x] Keys `mark` (`dot`, `line`, `text`), `x`, `y`, `z`, `x2`, `y2`, `z2`, `size`, `fill`, `text`. Tested by `every_mark_and_its_keys`
- [x] Views as ordinary ISN streams that read the model by calls; an uncovered span draws nothing. Tested by `the_readme_view_is_one_dot_that_turns_red_at_impact` and `a_span_no_scope_covers_draws_nothing`
- [x] Scenes at a coordinate, and families spread over a value input such as `star(k)`. Tested by `a_family_draws_one_mark_per_point_of_the_list`
- [x] Paths inside values for animated properties. Tested by `a_path_in_a_value_animates_a_key` and `a_fade_goes_one_channel_at_a_time`
- [x] Diagnostics for unknown keys, marks and colours. Tested by `an_unknown_key_suggests_the_key_one_edit_away`, `an_unknown_mark_is_named_and_not_drawn`, `each_bad_fill_has_its_own_code_and_is_not_drawn` and `a_bad_fill_says_how_to_bind_or_fix_it`
- [ ] Edits on the drawing flow back to the text that placed it
- [x] A scene format the workbench can draw without knowing ISN: [docs/scene.md](https://github.com/umayl/visn/blob/main/docs/scene.md), with the unused-dimension rule and the `position-missing` warning. Tested by `every_scene_in_docs_scene_is_the_real_one`, `every_scene_in_the_readme_is_the_real_one`, `a_scene_uses_the_dimensions_its_marks_write` and `a_mark_without_a_position_the_scene_uses_is_warned_of_and_drawn`
- [ ] Built-in views written in VISN, starting with Lanes (each stream on its own row along the axis) and Orbit (the axis bent into a circle); every other view starts as a copy of one of them
- [ ] Views built from coordinate transforms with known inverses, so dragging a mark through any such view writes back exactly (Orbit inverts by s = hypot(x, y) − r). A drag edits only a literal or binding it identifies uniquely, through a single inverse branch; otherwise it asks which to change or is refused with the reason. Orbit handles a negative radius, more than one turn and a zero turn
- [ ] Six pictures from other fields, each built from Lanes without new syntax: a piano roll, a Gantt chart, a timing diagram, animation keyframes, a budget and a route profile. One that needs new syntax refutes "VISN adds a vocabulary, not syntax"

## IV. Workbench

- [ ] Rust cores exposed to Flutter through a native library on desktop and WebAssembly on the web
- [ ] Editor showing ASCII source with Unicode display, keeping source offsets, with diagnostics and quick fixes
- [ ] Axis timeline: scopes as bars, gaps hatched, a scrubber for *t*
- [ ] Inspector: the winning declaration for every key, linked to its source, and the upflow tree behind it. It tells apart a model with no value, a view that fails, a mark that is drawn but invisible, and a stale drawing
- [ ] Panel of free inputs, bound by dragging a number or typing a value. A slider appears only where a bound is proven; a range seen in the data is labelled as seen
- [ ] VISN canvas that follows the scrubber, with edits on the canvas reflected in the source
- [ ] A persistent trail of choices that can be revisited
- [ ] Switching the canvas between views, previewed on the canvas itself; only the view chosen is recorded on the trail. The current view is named in the same words on the trail and in the menu. Walking back restores the view, its source revision and its inputs. The choice is kept in a file beside the program, and a shared study carries it
- [ ] Writing views without typing: four gestures, each writing a construct VISN already has: copy an existing view; drag a stream onto an edge of the canvas to map it to a key such as position, size or colour; draw the axis as a path, whose inverse is the nearest point on it, refused where the path crosses itself; give a selected span its own drawing. Every gesture writes VISN shown beside the canvas and is recorded on the trail. A first custom view needs no typing, and the first change to a built-in view makes a named copy
- [ ] Comparing two views side by side, sharing one scrubber: pointing at a mark in either half marks it in both and in the source, through the provenance both already carry. Comparing records nothing on the trail
- [ ] Views read off the interface thread. New input discards superseded answers so they cannot overwrite a newer view
- [ ] New input cancels a read already in progress, so it does not delay the next read
- [ ] Community views: any public GitHub repository with the topic `visn-view` and an open licence. A view is named by owner, repository and path, so there is no central namespace to moderate; GitHub's terms and reporting handle abuse
- [ ] An index of those repositories, rebuilt on a schedule in `umayl/isn-website` and served from `isn-lang.org`, recording each view's commit, licence, stars, author avatar and `isn check` result. The library sheet reads only the index, never the GitHub API; a pasted link resolves its commit directly
- [ ] Installing a view pins its commit and keeps a copy, so a deleted or rewritten repository breaks nothing; an update is previewed with your own program and applies only when accepted. Changes to an installed view stay local, and a copy keeps its parent's commit and licence
- [ ] Publishing from the workbench: GitHub sign-in by device flow creates the repository with the topic and a licence, without touching git. A view counts as published only once GitHub confirms the commit
- [ ] Authors' GitHub avatars and handles in the view library, on the site's library page and in a view's source header; the trail names authors by handle only
- [ ] Reads that reuse earlier work while a free input is dragged. Only memo entries that never read the dragged input survive, and every result equals a cold read
- [ ] Interned names freed with the program, so a session that recompiles on every keystroke does not grow without bound
- [ ] Builds for Windows, macOS, Linux and the web, published at `isn-lang.org/workbench`, usable by touch, by keyboard alone and with the NVDA and VoiceOver screen readers

## V. Editor support

In `umayl/vscode-isn`. The grammar came first. The core's JSON boundary now provides semantic tokens, hover and definition, and `isn lsp` adapts them for editors. The workbench still needs to consume the shared operations. The goal is for every squiggle and hover to come from the Rust core, so an editor shows exactly what the workbench shows and never runs a second idea of the language.

- [x] `isn.tmLanguage.json`: a TextMate grammar for `.isn` (scopes, the arrow, tags, numbers, keywords, comments, both spellings), shared by the extension, the highlighter on `isn-lang.org` and, later, GitHub. Tested by 177 scope assertions and by highlighting every program in the README
- [x] README code fences marked `isn` instead of `text`, so they highlight as soon as a highlighter knows the language
- [ ] Semantic tokens in `isn::api::respond`, shared by `isn json`, the workbench's editor and the language server: streams, anchors, value inputs, free names, block keys, `undefined` and shadowed natives told apart where they are used, which a TextMate grammar cannot do, and entries that never win dimmed. The core and LSP adapter implement this; workbench integration remains.
- [ ] Hover and navigation in the same function: the reading at a coordinate, the line that won it, and go-to on the winning declaration. The core and LSP adapter implement these operations; workbench integration remains.
- [ ] `isn lsp`: translates the Language Server Protocol to `api::respond`, so VS Code, Neovim, Zed and Helix show what `isn check` prints. The adapter exists and has protocol tests; integration across these editors remains to be verified.
- [ ] Extension: [highlighting and a language-server client](https://github.com/umayl/vscode-isn) are implemented and tested, including diagnostics, hover, navigation and semantic tokens where the server supports them. Quick fixes require server support. Unicode display of ASCII source with source offsets kept remains unresolved; the extension does not simulate it with decorations.
- [ ] GitHub highlighting through Linguist, once `.isn` files meet its usage threshold: about 2,000 files indexed in the past year, spread across many repositories, not counting the author's own

## VI. Proofs

Lean 4 proofs in [proofs/](proofs/), one file per section of README VIII. A proof item is checked when `lake build` checks it; what each file leaves out is in [proofs/README.md](proofs/README.md):

- [x] A. Definitions: coordinates, scopes, bodies, winners, prefixes, flattened keys
- [x] B. One winner
- [x] C. Swapping neighbours
- [ ] C. Integrate and check the counterexample to equal readings for scopes disjoint only within the initial parent; shifted reads can use another parent. The existing proof establishes equal readings for scopes disjoint outright, and equal local winners within a parent.
- [x] D. Containment
- [x] E. Layers
- [x] F. Hints preserve readings, with both merge counterexamples
- [x] G. Termination of shifted and same-coordinate self-reads, for finite starts and coordinates; value arguments that change; cycles through several streams excluded
- [ ] G. The memo bound on distinct self-reads
- [x] H. Comparisons are exact
- [x] I. Two counters: the simulation, and `probe` reads no value exactly when the machine halts
- [ ] I. The undecidability of two-counter halting (Minsky, 1967), cited but not mechanised
- [x] J. Static checks are exact: the checks agree for every finite anchor, survive clipping, and are constant on at most 4n + 1 pieces
- [ ] J. The sort and sweep, and their O(n log n) bound

## VII. Open questions

- **Comments.** `//` is adopted provisionally; the original notation had no comment syntax.
- **Infinite anchors.** What a call with an infinite anchor means, beyond `pulse(∞ₜ)`. The hint `[xₜ ⇒ xₜ + ∞ₜ]` to `[xₜ ⇒]` assumes a finite anchor, and fails at x = −∞.
- **`0·∞`.** An error for now; the alternative is a defined value.
- **Points-only lists.** They are exempt from the gap and sink warnings. Whether a list that is read between its points deserves a warning of its own.
- **Units.** `m` for metre collides with `m` for mass. Whether dimension types belong in the core, in the standard library, or nowhere.
- **List literals.** A shorthand such as `(4, 7, 1)` for a list stream, if hand-written lists prove common. The catch is that `(4)` is already just 4.
- **Readability.** How to test the claim that placement reads faster than conditional logic, and at what scale it stops holding.
- **Inferring views.** Sketching a picture and inferring the view that draws it needs a space of candidate views and a rule for choosing among them, both picked by hand. Held until that space can be derived.
- **Compiled reads.** Browsers and iOS forbid generating native code, so any compiled path beyond closures is either a desktop extra or a WebAssembly module built ahead of time; compiling once a stream has been called N times would need a hand-picked N. The open question is whether either is worth a second implementation that must give the same readings, `exact` flags, provenance and steps.
- **Gestures.** Whether copy, map to a key, draw the axis and scope a span suffice for the six pictures in III, or a further gesture is needed. Any addition must write an existing construct, not a hand-picked transform.
- **Reach.** Custom views fit anything measured along an ordered axis. Relations without one, such as graphs, org charts and prose, fit poorly.
