**Author:** Oladapo Oyelaja  
**Date:** 24 December 2026

# Roadmap

ISN is specified in the [README](README.md), and its grammar in [isn.ebnf](isn.ebnf). This roadmap tracks how the specification becomes four working repositories, each depending only on the ones before it:

| Repository | Holds | Builds on |
| --- | --- | --- |
| `umayl/isn` | the specification, the grammar, the reference implementation (a Rust library and command-line tool) and the proofs | nothing |
| `umayl/visn` | VISN, a visual vocabulary written in ISN's own syntax, and the code that turns a description into a scene | `isn` |
| `umayl/isn-workbench` | the workbench, a Flutter application for desktop and the web over the Rust cores | `isn`, `visn` |
| `umayl/vscode-isn` | the Visual Studio Code extension: the grammar now, the rest after the workbench | `isn` |

An item is checked only when it is implemented **and** a test reproduces the behaviour the specification describes.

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
- [ ] Lexer for ASCII and Unicode spellings (`=>`/`⇒`, `_t`/`ₜ`, `inf`/`∞`, `*`/`·`, `-`/`−`, `^2`/`²`), with source offsets for every token
- [ ] Repeated `_t` split off as tags; no name ending in `_t`
- [ ] Layout rules: a line break ends a top-level binding outside brackets; `(` at the start of a line never begins a call
- [ ] `//` line comments (provisional)
- [ ] Parser with error recovery, so one mistake does not hide the rest of the file
- [ ] Desugaring to the core, one rule per row of README VII.C
- [ ] Static rules: block values hold only keyed entries; definition names take no subscript; `t` and `progress` reserved; paths need a finite, non-point scope; no juxtaposition
- [ ] Formatter that normalizes spelling to canonical ASCII, or to the Unicode display

### I.B. Read

- [ ] Exact rational numbers and ±∞; meaningless results (`-inf + inf`, `1/0`, provisionally `0*inf`) as errors; approximate natives (`exp`, `sin`, `cos`, `sqrt`) labelled as approximate. Started in [src/num.rs](src/num.rs), untested
- [ ] The nearest float of every finite exact value, however long its fraction. Today a 1,389-character fraction near 0.606 reports `float: null`, which [docs/json.md](docs/json.md) reserves for infinity
- [x] Scopes, omitted ends and clipping by the parent
- [x] Later wins, per key, with provenance for every value
- [x] Same-coordinate self-reads see only the entries above (`boost`)
- [x] Visibility per stream, not per file: a stream may call one defined below it
- [x] Nesting: children read at the parent's coordinate and clipped by its scope
- [x] Calls, anchors, shifted self-calls and streams passed by name
- [x] Free names kept as symbols; partial binding
- [x] Units as free names: products cancel, bindings convert, unlike sums stay symbolic
- [x] `undefined` as a declaration that claims its scope by order
- [x] `[undefinedₜ]` catches a coordinate with no value; `[⇒]` never does
- [x] An undefined endpoint makes readings inside its possible reach `undefined`, with the endpoint as provenance
- [x] A value that is only a read passes *no value* through; arithmetic on *no value* is an error naming the gap
- [x] Paths inside values (`a ⇒ b`, `progress`)
- [ ] Memoized reads, loop detection at one coordinate, and a host-supplied step budget that reports *unfinished*
- [x] Six outcomes, as in README VII.D: value, gap, `undefined`, unknown coverage, error, unfinished

### I.C. Check

- [ ] Errors: parse failures, `2v` and `a/2v`, `xₜ: 1`, calling a number, self-calls moving away from their base, same-coordinate reads with nothing above, meaningless arithmetic, a value passed where a stream is read
- [ ] Warnings: never-wins entries (per key); gaps after a stream starts and a missing terminal sink, for streams containing a span only (points-only lists exempt); likely typos of defined names; `undefined` as a literal endpoint; redundant tags; unlike units added
- [ ] Hints, each offered only when its rewrite provably changes no reading: `[xₜ ⇒ xₜ + ∞ₜ]` for finite anchors, `[-∞ₜ ⇒ ∞ₜ]`, `[aₜ ⇒ aₜ]`, wrapper streams that are only constants, merging adjacent equal entries
- [ ] Negative tests: no wrapper hint for `velocity(xₜ + 1ₜ, falling)` (it reads `{}` at x + 0.5); no merge hint for the two counterexamples in README VIII.F (9 against 8; 1/2 against 1/4); no point hint for `[undefinedₜ ⇒ undefinedₜ]`, which is not the catcher `[undefinedₜ]`
- [ ] Direction errors only when no later entry covers part of the recursive scope: `s(a_t){[a_t+1_t=>]:s(a_t-1_t), [a_t+2_t]:1}` reports no error, reads 1 at a + 1 (through one self-call) and at a + 2, and ends as *unfinished* at a + 3
- [x] Block merging after a plain value: `[=>]:{a:1}, [0_t=>]:0, [1_t=>]:{b:2}` reads `{b:2}` at 1, not `{a:1, b:2}`
- [x] A cycle through two streams (`a` reads `b(t + 1ₜ)`, `b` reads `a(t + 1ₜ)`) ends as *unfinished* under the step budget, not as an error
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

- [ ] `abs`, `min`, `max`, `clamp`, `outside`, `zero`
- [ ] `eq`, `not`, `breaks`; *and* and *or* as arithmetic
- [ ] `pulse`, `running`
- [ ] Comparison streams in the style of `below40` and `under40`

### I.F. Command line

- [x] `isn check FILE` for diagnostics
- [ ] `isn read FILE EXPR --at T [--bind NAME=VALUE]` for readings with provenance
- [ ] `isn query FILE ...` for the queries in I.D
- [x] JSON output for editors and the workbench: `isn json`, in the shape of [docs/json.md](docs/json.md)

### I.G. The README as a test suite

Each reading in the README becomes a test, so the document cannot drift from the implementation:

- [x] I: the ball and its provenance column
- [x] II: `signal`; the per-key table; `boost`; `sensor`, `yaw` and `ramp`; `late`; exact `0.1 + 0.2`; operator precedence (`-x²`, `2^3^2`)
- [ ] III: reading behind and ahead; the recurrence `x`; the direction table; `light`; `total` and its error at 5; the same-coordinate loop; the missing base; `drop` and `bounce`, with and without the rest scope
- [x] IV: free names and partial binding; the split on `drop`; `patient`; units, including `lbf`
- [x] V: every pattern, on exact boundaries
- [ ] VI: the long and short ball read the same at every coordinate; each hint row
- [ ] VII: every diagnostic in VII.G, reproduced exactly; the six outcomes in VII.D; the trace tree; the read span in VII.F
- [ ] VIII: the counterexamples in F; the construction in H; a small machine through the construction in I

### I.H. Harder demonstrations

Each of these was explored in a throwaway harness during design. The claims they support enter the README as results only once the reference implementation reproduces them:

- [ ] The two-counter construction of README VIII.I, run on a machine that halts and one that does not
- [ ] A Collatz probe checked up to a horizon, reported as *unproven* beyond it
- [ ] Requirements monitors for NASA's FRET finite-state-machine case study, compared against FRET's own formulas
- [ ] A static check for conflicting requirements from scope endpoints alone

### I.I. Libraries and solvers

The core never solves ([README III.D](README.md#iiid-what-never-finishes), [X](README.md#x-known-limitations)). A solver is an ordinary stream that takes the rate law as an input, as `running` takes a stream; `euler` and `midpoint` written that way already read on the current core.

- [ ] `euler` and `midpoint` in the standard library. The step width, and any tolerance, are arguments the caller writes; no solver supplies a default
- [ ] The solver is chosen in the program: as an input, `simulate(euler, 1/4)`, or as a free name that stays symbolic until bound. A binding from project settings or `--bind` shows on the trail and travels with a shared study; nothing outside the program changes a reading ([README VII.H](README.md#viih-profiles))
- [ ] A solver's readings name it and its step width through provenance (*via `euler`, h = 1/4*). The core reads 2401/4096 exactly and cannot know that the stream approximates a rate law, so the label comes from the call, not from the number
- [ ] Imports by GitHub owner, repository, path and pinned commit, kept as a local copy, as installed views are. Spans name the file they come from, so provenance and stepping cross the import
- [ ] Imported code is ISN only. A native solver would bypass provenance, stepping and the diff tests; ISN can do no I/O and the host's step budget bounds it, so an import needs no trust
- [ ] Solver reads grow linearly with the number of steps. On `main`, forward Euler costs 505 µs a step at 256 steps and 6,201 µs at 4,096, against a steady 13 µs for plain chains: a stream that calls its own input carries every enclosing scope in its memo key

## II. Benchmarks

Benchmarks start once the core reads and checks, and their results go into the README's benchmarks section. Until then the README makes no claim about speed.

- [ ] Read throughput, cold and memoized
- [ ] Check time against the number of entries, confirming O(n log n) for the line sweep
- [ ] Exact rationals against floating point on the same descriptions
- [ ] The same descriptions written in established tools

Design-time harness notes, recorded so they can be checked, not claimed. A bit-plane layout stepped about 6.98 G ticks/s on one thread, against 0.197 G for a structure-of-arrays `f64` layout. A closed-form jump read `u(1e18)` in about 0.0003 ms.

## III. VISN

- [ ] Keys `mark` (`dot`, `line`, `text`), `x`, `y`, `z`, `x2`, `y2`, `z2`, `size`, `fill`, `text`
- [ ] Views as ordinary ISN streams that read the model by calls; an uncovered span draws nothing
- [ ] Scenes at a coordinate, and families spread over a value input such as `star(k)`
- [ ] Paths inside values for animated properties
- [ ] Diagnostics for unknown keys, marks and colours
- [ ] Edits on the drawing flow back to the text that placed it
- [ ] A scene format the workbench can draw without knowing ISN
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
- [ ] Views read off the interface thread and are cancelled by new input, so a slow view cannot freeze the workbench
- [ ] Community views: any public GitHub repository with the topic `visn-view` and an open licence. A view is named by owner, repository and path, so there is no central namespace to moderate; GitHub's terms and reporting handle abuse
- [ ] An index of those repositories, rebuilt on a schedule in `umayl/isn-website` and served from `isn-lang.org`, recording each view's commit, licence, stars, author avatar and `isn check` result. The workbench reads only the index, never the GitHub API
- [ ] Installing a view pins its commit and keeps a copy, so a deleted or rewritten repository breaks nothing; an update is previewed with your own program and applies only when accepted. Changes to an installed view stay local, and a copy keeps its parent's commit and licence
- [ ] Publishing from the workbench: GitHub sign-in by device flow creates the repository with the topic and a licence, without touching git. A view counts as published only once GitHub confirms the commit
- [ ] Authors' GitHub avatars and handles in the view library, on the site's library page and in a view's source header; the trail names authors by handle only
- [ ] Builds for Windows, macOS, Linux and the web, published at `isn-lang.org/workbench`, usable by touch, by keyboard alone and with the NVDA and VoiceOver screen readers

## V. Editor support

In `umayl/vscode-isn`. The grammar came first; everything after it is built after the workbench. Every squiggle and hover comes from the Rust core, so an editor shows exactly what the workbench shows and never runs a second idea of the language.

- [x] `isn.tmLanguage.json`: a TextMate grammar for `.isn` (scopes, the arrow, tags, numbers, keywords, comments, both spellings), shared by the extension, the highlighter on `isn-lang.org` and, later, GitHub. Tested by 177 scope assertions and by highlighting every program in the README
- [x] README code fences marked `isn` instead of `text`, so they highlight as soon as a highlighter knows the language
- [ ] Extension: highlighting, Unicode display of ASCII source with source offsets kept, and diagnostics and quick fixes from `isn json` ([docs/json.md](docs/json.md))
- [ ] Language server over the core: semantic tokens that tell streams, anchors, value inputs, free names, block keys and `undefined` apart, and dim entries that never win
- [ ] Hover and navigation: the reading at a coordinate, the line that won it, and go-to on the winning declaration
- [ ] GitHub highlighting through Linguist, once `.isn` files meet its usage threshold: about 2,000 files indexed in the past year, spread across many repositories, not counting the author's own

## VI. Proofs

Lean 4 proofs in `proofs/`, one file per section of README VIII:

- [ ] A. Definitions: coordinates, scopes, bodies, winners, prefixes, flattened keys
- [ ] B. One winner
- [ ] C. Swapping neighbours
- [ ] D. Containment
- [ ] E. Layers
- [ ] F. Hints preserve readings, with both merge counterexamples
- [ ] G. Termination of shifted and same-coordinate self-reads; König's lemma for value arguments that change; cycles through several streams excluded
- [ ] H. Comparisons are exact
- [ ] I. Two counters
- [ ] J. Static checks are exact

## VII. Open questions

- **Comments.** `//` is adopted provisionally; the original notation had no comment syntax.
- **Infinite anchors.** What a call with an infinite anchor means, beyond `pulse(∞ₜ)`. The hint `[xₜ ⇒ xₜ + ∞ₜ]` to `[xₜ ⇒]` assumes a finite anchor, and fails at x = −∞.
- **`0·∞`.** An error for now; the alternative is a defined value.
- **Points-only lists.** They are exempt from the gap and sink warnings. Whether a list that is read between its points deserves a warning of its own.
- **Units.** `m` for metre collides with `m` for mass. Whether dimension types belong in the core, in the standard library, or nowhere.
- **List literals.** A shorthand such as `(4, 7, 1)` for a list stream, if hand-written lists prove common. The catch is that `(4)` is already just 4.
- **Approximate arithmetic.** Only `exp`, `sin`, `cos` and `sqrt` make approximate numbers, and an exact solver's fractions grow with every step: 6,783 characters after 1,024 Euler steps. How a solver asks for floating point without new syntax; a native `approx(x)` is one option.
- **Names across imports.** Whether two imports that define the same name are an error, or are told apart by the import.
- **`solve`.** Algebraic loops are errors in the core. Whether a library `solve` for them can be written in ISN, as `euler` integrates a rate law.
- **Readability.** How to test the claim that placement reads faster than conditional logic, and at what scale it stops holding.
- **Inferring views.** Sketching a picture and inferring the view that draws it needs a space of candidate views and a rule for choosing among them, both picked by hand. Held until that space can be derived.
- **Gestures.** Whether copy, map to a key, draw the axis and scope a span suffice for the six pictures in III, or a further gesture is needed. Any addition must write an existing construct, not a hand-picked transform.
- **Reach.** Custom views fit anything measured along an ordered axis. Relations without one, such as graphs, org charts and prose, fit poorly.
