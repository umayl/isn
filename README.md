**Author:** Oladapo Oyelaja  
**Date:** 25 December 2026

# ISN

> *"By relieving the brain of all unnecessary work, a good notation sets it free to concentrate on more advanced problems, and in effect increases the mental power of the race."* — Alfred North Whitehead, *An Introduction to Mathematics* (1911)

I have been programming since I was eight or nine, and over the years I have become accustomed to judging a solution not only by whether it works, but by the means through which it does. That habit followed me into an AP Calculus BC class, where I found myself trying to rationalize the assignments placed in front of me. The reasoning behind the methods seemed sound; the way they were conveyed did not. "That works, but there's surely a better way to convey this," I thought to myself, repeatedly.

Mathematical notation and programming languages are the same ontological pursuit: both are attempts to abstract the world around us. Stripped of their instruments, both perform the same operation—distilling the irreducible complexity of reality into coherent, deterministic structure. Why, then, do two fields confronting the same problem—continuity, or rather, continuous change—arrive at such different solutions? Mathematics reaches for ever more sophisticated abstraction, extending algebra with limits, calculus and analysis to describe what algebra alone cannot capture. Computer science faces the inverse problem, approximating a continuous world inside discrete machinery. One builds abstractions that reason about continuity; the other approximates continuity with discrete representations.

Perhaps the divergence is a consequence of the notations themselves. If both fields face the same tension between continuous phenomena and discrete representation, there may be a lower-level notation from which both approaches can be derived. Strip change down to two questions—*where does a value hold, and which declaration wins?*—and the paradox loosens. A continuous span and a discrete instant become one construct, written with or without an arrow. An event is simply a later declaration that wins its instant. A piecewise function, a state machine and a running total become the same object: values placed along an axis.

What follows is that notation: **ISN** (Interval-Scoped Notation), a declarative notation for hybrid continuous-discrete streams, and a strict language derived from it.

**Status.** This document is the specification, and the reference implementation in Rust reads it. `isn check` reports errors, and `isn json` returns [readings](#g-reading) with their [provenance](#g-provenance) ([XI.A](#xia-the-toolchain)). A program below that a test reads carries a *Tested by* link to that test in [tests/readme.rs](tests/readme.rs), so a tested reading cannot drift from the reader. Warnings, hints, info and the queries of [VII.F](#viif-queries) are specified but not built, and the [roadmap](ROADMAP.md) separates what is specified from what is implemented and tested. Two companion projects build on it: **VISN**, views written in ISN's own syntax, whose vocabulary and scene format are built in [umayl/visn](https://github.com/umayl/visn); and a **workbench** for editing, scrubbing and inspecting both, which is planned ([XI](#xi-ecosystem-and-roadmap)).

## Contents

**The notation.** Unicode, as it is written by hand and as editors will display it.

- [**I. A first stream**](#i-a-first-stream): the whole idea, in one example
- [**II. Primitives**](#ii-primitives): the rules everything else is built from<br><sub>[One axis](#iia-one-axis) · [Streams and scopes](#iib-streams-and-scopes) · [Later wins, per key](#iic-later-wins-per-key) · [Gaps, `undefined` and the terminal sink](#iid-gaps-undefined-and-the-terminal-sink) · [Nesting](#iie-nesting) · [Values](#iif-values)</sub>
- [**III. Calls, anchors and feedback**](#iii-calls-anchors-and-feedback): streams that read other streams, and themselves<br><sub>[Inputs](#iiia-inputs) · [Reading behind and ahead](#iiib-reading-behind-and-ahead) · [Cycles and running totals](#iiic-cycles-and-running-totals) · [What never finishes](#iiid-what-never-finishes)</sub>
- [**IV. Free names and units**](#iv-free-names-and-units): names bound nowhere stay symbols, and units are such names
- [**V. Patterns**](#v-patterns): common constructs in ordinary ISN, none of them a feature<br><sub>[Comparisons instead of `if`](#va-comparisons-instead-of-if) · [Arithmetic helpers](#vb-arithmetic-helpers) · [Logic as arithmetic](#vc-logic-as-arithmetic) · [Events](#vd-events) · [Running totals and windows](#ve-running-totals-and-windows) · [Lists and families](#vf-lists-and-families) · [State machines](#vg-state-machines) · [Requirement monitors](#vh-requirement-monitors)</sub>
- [**VI. Shorthands**](#vi-shorthands): the long form of the first stream, and each step that shortens it

**The language.** The same text in strict ASCII, what a machine does with it, and proofs of the rules it leans on.

- [**VII. The language**](#vii-the-language): everything needed to implement it, starting from the [grammar](isn.ebnf)<br><sub>[From notation to language](#viia-from-notation-to-language) · [Grammar](#viib-grammar) · [Desugaring](#viic-desugaring) · [How a reading is computed](#viid-how-a-reading-is-computed) · [Architecture](#viie-architecture) · [Queries](#viif-queries) · [Diagnostics](#viig-diagnostics) · [Profiles](#viih-profiles)</sub>
- [**VIII. Formal proofs**](#viii-formal-proofs): each claim stated in full, its proof folded beneath it<br><sub>[Definitions](#viiia-definitions) · [One winner](#viiib-one-winner) · [Swapping neighbours](#viiic-swapping-neighbours) · [Containment](#viiid-containment) · [Layers](#viiie-layers) · [Hints preserve readings](#viiif-hints-preserve-readings) · [Termination](#viiig-termination) · [Comparisons are exact](#viiih-comparisons-are-exact) · [Two counters](#viiii-two-counters) · [Static checks are exact](#viiij-static-checks-are-exact)</sub>

**Context.** Where ISN sits among other work, where it stops, and what is built on it.

- [**IX. Related work**](#ix-related-work): neighbours found afterwards, each better at its own job
- [**X. Known limitations**](#x-known-limitations): what ISN approximates, rejects, cannot decide or has not measured
- [**XI. Ecosystem and roadmap**](#xi-ecosystem-and-roadmap): how to run a program, and the projects built on ISN<br><sub>[The toolchain](#xia-the-toolchain) · [VISN](#xib-visn) · [The workbench](#xic-the-workbench) · [Editor support](#xid-editor-support) · [Benchmarks](#xie-benchmarks) · [Proofs in Lean](#xif-proofs-in-lean)</sub>

**Back matter.** The [Glossary](#glossary), the [Chronology](#chronology) of the design, the [Conclusion](#conclusion) and [Acknowledgements](#acknowledgements).

## I. A first stream

A ball falls for two units of *t*, strikes the ground, and moves on:

```isn
ball(xₜ) {
    [xₜ ⇒ xₜ + 2ₜ] : {
        velocity: falling,
    },
    [xₜ + 2ₜ ⇒] : {
        velocity: speed,
        mass: empty,
    },
    [xₜ + 2ₜ] : {
        velocity: stopped,
    },
}
```
<sub>Tested by [`i_the_ball`](tests/readme.rs#L194-L209) · [`iii_b_reading_behind_and_ahead`](tests/readme.rs#L363-L375) · [`iv_free_names_and_units`](tests/readme.rs#L464-L488) · [`vi_the_long_form_reads_like_the_short_form`](tests/readme.rs#L540-L549)</sub>

Read from `x = 0`, as `ball(0ₜ)`:

| *t* | Reading | Supplied by |
| --- | --- | --- |
| −1 | no value | nothing: no [scope](#g-scope) covers −1 |
| 0, 1, 1.99 | `{ velocity: falling }` | line 3 |
| 2 | `{ velocity: stopped, mass: empty }` | `velocity` by line 10, `mass` by line 7 |
| 2.01, 3, 100 | `{ velocity: speed, mass: empty }` | lines 6 and 7 |

The same [stream](#g-stream), laid along the [axis](#g-axis). Each bar is where a line applies; where bars overlap, the one written later wins:

```mermaid
gantt
    title ball(0ₜ), read along t
    dateFormat X
    axisFormat %s
    tickInterval 1second
    section scopes
    line 2 · [xₜ ⇒ xₜ + 2ₜ] : s1, 0, 2
    line 5 · [xₜ + 2ₜ ⇒], on to ∞ₜ : s2, after s1, 3s
    line 9 · [xₜ + 2ₜ] : milestone, s3, after s1, 0s
    section velocity
    falling, line 3 : v1, 0, 2
    stopped, line 10 : milestone, v2, after s1, 0s
    speed, line 6 : v3, after s1, 3s
    section mass
    empty, line 7 : m1, after s1, 3s
```

* **One construct for both kinds of change.** `[xₜ ⇒ xₜ + 2ₜ]` is a continuous [span](#g-span). `[xₜ + 2ₜ]` drops the arrow and becomes a single instant: the impact.
* **Later wins, key by key.** Three scopes meet at t = 2. The impact is written last, so it wins `velocity`. It says nothing about `mass`, so `mass` still comes from line 7.
* **A terminal sink.** `[xₜ + 2ₜ ⇒]` omits its end, so it runs to ∞ₜ. After its last change, the ball stays defined.
* **Abstract states.** `falling`, `speed`, `stopped` and `empty` are defined nowhere. They are [free names](#g-free-name) ([IV](#iv-free-names-and-units)): readings keep them as symbols until something binds them.

An earlier draft of this document wrote the impact second. The span written after it then won at t = 2, and the impact never showed. The checker is specified to report exactly this case as a warning, a declaration that never wins ([VII.G](#viig-diagnostics)); warnings are not built yet.

<sub>[↑ contents](#contents) · [II. Primitives →](#ii-primitives)</sub>

## II. Primitives

### II.A. One axis

The subscript *t* marks the axis of progression. It is most naturally read as time, but nothing makes it temporal: it can be distance, temperature, an index or any other trajectory. A subscript states which axis the value on its left lives on: `2ₜ` is a [coordinate](#g-coordinate), `2` is a number. Tagging twice changes nothing, `(fₜ)ₜ = fₜ`, and the checker is specified to flag the second tag ([VII.G](#viig-diagnostics)).

There is one axis. Every other progression is either an [input](#g-input), like `v` in `velocity(xₜ, v)`, or a stream whose output becomes another stream's coordinate ([V.A](#va-comparisons-instead-of-if)). Inside a value, a bare `t` is the coordinate being read.

### II.B. Streams and scopes

A stream is a name, optional inputs and a body of [entries](#g-entry). Each entry is a scope, a colon and a value:

```isn
signal() {
    [⇒] : 0,
    [0ₜ ⇒ 5ₜ] : 1,
    [3ₜ] : 2,
}
```
<sub>Tested by [`ii_b_signal`](tests/readme.rs#L212-L215) · [`ii_b_1_streams_are_passive`](tests/readme.rs#L218-L224) · [`xi_a_the_toolchain`](tests/readme.rs#L632-L663)</sub>

`signal` reads 0 before 0, 1 from 0 to 5, 2 at exactly 3, and 0 again after 5.

| Scope | Covers |
| --- | --- |
| `[a ⇒ b]` | every coordinate from *a* to *b*, both ends included |
| `[a]` | the single coordinate *a* |
| `[a ⇒]` | *a* onward; the missing end is ∞ₜ, clipped by the parent |
| `[⇒ b]` | up to *b*; the missing start is −∞ₜ, clipped by the parent |
| `[⇒]` | the whole parent span |

Four rules follow from this shape.

#### II.B.1. Streams are passive

A stream holds no state and pushes nothing. It produces a value only when it is read at a coordinate, and any stream may read it at any coordinate, ahead as easily as behind:

```isn
ahead() {
    [⇒] : signal(t + 1ₜ),
}
```
<sub>Tested by [`ii_b_1_streams_are_passive`](tests/readme.rs#L218-L224)</sub>

| at | `signal` | `ahead` | why |
| --- | --- | --- | --- |
| −2 | 0 | 0 | `signal` at −1: the first line |
| −1 | 0 | 1 | `signal` at 0 |
| 2 | 1 | 2 | `signal` at 3: the [point](#g-point) |
| 4 | 1 | 1 | `signal` at 5, the end of its scope |
| 4.5 | 1 | 0 | `signal` at 5.5: the first line again |

`ahead` did not wait for `signal` to reach 5. Nothing runs between reads, and nothing is stored: a coordinate is a place to read, not a clock that ticks.

#### II.B.2. Every value has a scope

Even a constant has a scope: `[⇒] : 3`. A value on its own is not an entry, and the error says what an entry is:

```text
error: expected an entry, found a number
 --> bad.isn:2:5
  |
2 |     3,
  |     ^ an entry is `[scope] : value`, `name: value` or `name(inputs)`
```
<sub>Tested by [`ii_b_2_every_value_has_a_scope`](tests/readme.rs#L227-L230)</sub>

A **[fallback](#g-fallback)** is a broad scope written first, as `[⇒] : 0` is in `signal`. Later scopes override it where they apply. Written last, the same scope overrides everything above it:

```isn
flat() {
    [0ₜ ⇒ 5ₜ] : 1,
    [⇒] : 0,
}
```
<sub>Tested by [`ii_b_2_every_value_has_a_scope`](tests/readme.rs#L227-L230)</sub>

`flat` reads 0 at 2 and at −1: at every coordinate. The order of entries is the order of precedence ([II.C](#iic-later-wins-per-key)).

#### II.B.3. The name-value shorthand

`name: value` means a stream whose one entry is `[⇒] : value`: a constant over the whole enclosing span. These two read 40 at every coordinate:

```isn
limit: 40

limit2() {
    [⇒] : 40,
}
```
<sub>Tested by [`ii_b_3_the_name_value_shorthand`](tests/readme.rs#L233-L246)</sub>

Inside a [block](#g-block) value, the [shorthand](#g-shorthand) reads like a CSS declaration:

```isn
door() {
    [⇒] : {
        state: closed,
    },
    [2ₜ ⇒ 4ₜ] : {
        state: open,
        alarm: on,
    },
}
```
<sub>Tested by [`ii_b_3_the_name_value_shorthand`](tests/readme.rs#L233-L246)</sub>

| at | `door` |
| --- | --- |
| 1 | `{ state: closed }` |
| 2, 3 and 4 | `{ state: open, alarm: on }` |
| 5 | `{ state: closed }` |

The shorthand defines a whole stream, so its name takes no subscript. A value at one point needs a point scope, and the error says how to write it:

```text
error: a definition name takes no subscript
 --> mark.isn:2:5
  |
2 |     xₜ: 1,
  |     ^^ `x` tagged with `_t`
  |
  = help: a value at the point `x` is written `[x_t] : 1`
```
<sub>Tested by [`ii_b_3_the_name_value_shorthand`](tests/readme.rs#L233-L246)</sub>

```isn
mark(xₜ) {
    [xₜ] : 1,
}
```
<sub>Tested by [`ii_b_3_the_name_value_shorthand`](tests/readme.rs#L233-L246)</sub>

`mark(2ₜ)` reads 1 at 2, and has no value at 1 or at 2.5. [VI](#vi-shorthands) gives every shorthand and the condition under which it means the same as its long form.

#### II.B.4. Lists

A [list](#g-list) is a stream of points over an index:

```isn
xs() {
    [0ₜ] : 3,
    [1ₜ] : 1,
    [2ₜ] : 4,
    [3ₜ] : 1,
    [4ₜ] : 5,
}
```
<sub>Tested by [`ii_b_4_lists`](tests/readme.rs#L249-L258) · [`iii_c_cycles_and_totals`](tests/readme.rs#L388-L398) · [`v_patterns`](tests/readme.rs#L491-L523) · [`vii_g_errors_found_by_a_read`](tests/readme.rs#L596-L605)</sub>

`xs` reads 4 at 2. It has no value at 2.5 or at 5: between and beyond its points, no scope covers the coordinate.

There are no variadic arguments. A stream that works on a list takes the list as one input and reads it at an index:

```isn
nth(list, i) {
    [⇒] : list(iₜ),
}
```
<sub>Tested by [`ii_b_4_lists`](tests/readme.rs#L249-L258)</sub>

| call | reading | why |
| --- | --- | --- |
| `nth(xs, 2)` | 4 | the point at 2 |
| `nth(xs, 2.5)` | no value | between two points |
| `nth(xs, 7)` | no value | past the last point |

Passing the items one by one does not make a list. It is a call with too many inputs:

```isn
top() {
    [⇒] : nth(3, 1, 4),
}
```
<sub>Tested by [`ii_b_4_lists`](tests/readme.rs#L249-L258)</sub>

```text
error: `nth` takes 2 inputs, but this call gives 3
 --> top.isn:2:11
  |
2 |     [⇒] : nth(3, 1, 4),
  |           ^^^^^^^^^^^^ wrong number of inputs
```
<sub>Tested by [`ii_b_4_lists`](tests/readme.rs#L249-L258)</sub>

### II.C. Later wins, per key

Within a stream, each entry supersedes the entries before it wherever they overlap. When both values are blocks, precedence is settled separately for each key, as the CSS cascade settles each property; in every other case the later value replaces the earlier one.

```isn
s() {
    [0ₜ ⇒ 2ₜ] : {
        velocity: falling,
        mass: full,
    },
    [1ₜ ⇒] : {
        velocity: speed,
    },
}
```
<sub>Tested by [`ii_c_later_wins_per_key`](tests/readme.rs#L261-L268)</sub>

| *t* | Per key (ISN) | Whole block (rejected) |
| --- | --- | --- |
| 0.5 | `{ velocity: falling, mass: full }` | `{ velocity: falling, mass: full }` |
| 1.5 | `{ velocity: speed, mass: full }` | `{ velocity: speed }` |
| 3 | `{ velocity: speed }` | `{ velocity: speed }` |

Replacing whole blocks would erase `mass` the moment `velocity` changed, and the ball in [I](#i-a-first-stream) would lose its mass at the instant of impact.

**Top-down at the same coordinate.** A stream may read itself at the coordinate it is defining, but it sees only the entries above the one doing the reading:

```isn
boost() {
    [⇒] : 2,
    [0ₜ ⇒ 1ₜ] : boost(t)·10,
}
```
<sub>Tested by [`ii_c_top_down_at_the_same_coordinate`](tests/readme.rs#L271-L277)</sub>

`boost` reads 2 outside [0, 1] and 20 on it: line 3 reads `boost(t)` and sees only line 2. Delete line 2, and the same read has nothing to see: it is an error ([III.D.1](#iiid1-same-instant-loops)). Visibility is per stream, not per file. Any stream can call any other, above or below it: `drop` in [III.D](#iiid-what-never-finishes) calls `bounce`, which is defined after it.

### II.D. Gaps, `undefined` and the terminal sink

A coordinate that no scope covers has no value. [Gaps](#g-gap) are legal and deliberate: they are how a stream says *nothing here*, and they are never filled silently. Because the bounds of every scope are written on the page, a discontinuity is visible where it occurs instead of hidden in the logic.

Two warnings, specified but not built yet, guard against accidents. Once a stream with a span has started, an uncovered stretch is a warning. So is a last span that stops short of ∞ₜ: the final transition should be a **[terminal sink](#g-terminal-sink)**, a scope that reaches ∞ₜ, so the stream stays defined after its last change. A stream of points alone is a list, read at its points, and neither warning applies to it.

**`undefined` is a declaration.** It claims its scope like any other value and wins or loses by order:

```isn
sensor() {
    [⇒] : 20 + 2·t,
    [3ₜ ⇒ 4ₜ] : undefined,
}
```
<sub>Tested by [`ii_d_undefined_and_the_catcher`](tests/readme.rs#L280-L291)</sub>

`sensor` reads 24 at 2, `undefined` from 3 to 4, and 30 at 5. A gap and `undefined` both mean *no value*, but only `undefined` overrides: a gap cannot hide what an earlier entry declared. Writing `undefined` also tells the checker a gap is deliberate, so the planned gap warning stays quiet.

**`[undefinedₜ]` catches a missing coordinate.** When a stream is read at a coordinate that itself has no value, the only entry that can answer is `[undefinedₜ]`, the [catcher](#g-catcher), as SQL's `IS NULL` is the only test that catches a null. `[⇒]` covers every number but never catches `undefined`, so a fallback cannot hide a failed input:

```isn
yaw() {
    [⇒] : 0,
    [20ₜ ⇒ 60ₜ] : 3·(t - 20),
    [undefinedₜ] : hold,
}
```
<sub>Tested by [`ii_d_undefined_and_the_catcher`](tests/readme.rs#L280-L291)</sub>

`yaw(sensor(t)ₜ)` reads 12 at 2, `hold` at 3.5 and 30 at 5. Without line 4 it would read `undefined` at 3.5, naming `sensor` as the cause. Since no other scope can cover an [undefined](#g-undefined) coordinate, line 4 means the same written first or last.

**An undefined endpoint makes coverage unknown.** If a scope's end has no value, nobody knows what the scope covers. Readings inside its possible reach are `undefined`, with the endpoint as their provenance; they never fall through to earlier entries:

```isn
ramp() {
    [⇒] : 0,
    [undefinedₜ ⇒ 5ₜ] : 1,
}
```
<sub>Tested by [`ii_d_an_undefined_endpoint`](tests/readme.rs#L294-L299)</sub>

`ramp` reads `undefined` at 3 and 0 at 6, past the known end. A comparison in the IEEE or SQL style would read 0 at 3 and hide the failure. Written literally, as here, an undefined endpoint is specified as a warning, because every intent behind it has a precise spelling:

| Intent | Write |
| --- | --- |
| it never happens | `∞ₜ`: an event that never happens sits at infinity |
| it never ends | omit the end: `[xₜ ⇒]` |
| it is real, but not known yet | a free name: `[xₜ ⇒ endₜ]` ([IV](#iv-free-names-and-units)) |
| nothing belongs here | a gap, or `: undefined` written after what it overrides |

A computed endpoint that fails behaves the same way, without the warning. A plain `: undefined` value is ordinary and draws no warning.

### II.E. Nesting

A value can itself be a block of named streams. Children are read at the parent's coordinate and clipped by the parent's scope: a child cannot outlive or escape the span that contains it.

```isn
velocity(xₜ, v) {
    [xₜ ⇒] : v,
}

late(xₜ) {
    [xₜ ⇒ xₜ + 2ₜ] : {
        velocity(xₜ + 1ₜ, falling),
    },
}
```
<sub>Tested by [`ii_e_nesting`](tests/readme.rs#L302-L305)</sub>

At 0.5, `late(0ₜ)` reads `{}`: the parent's span covers 0.5, but the child has not started. At 1.5 it reads `{ velocity: falling }`. At 3 it reads nothing at all, because the parent's span has ended, however long the child would have run. [VIII.D](#viiid-containment) proves that no child ever escapes.

### II.F. Values

Operators bind in this order, tightest first:

| Level | Operators | Grouping |
| --- | --- | --- |
| 1 | calls `f(…)` and the subscript `ₜ` | left to right |
| 2 | `^` | right to left: `2^3^2` is `2^9` |
| 3 | unary `-` | |
| 4 | `·` `/` | left to right |
| 5 | `+` `-` | left to right |

So `-x²` is `−(x²)`, and `f(x)ₜ` tags the result of the call. With nothing else defined, these read the same at every coordinate:

| Written | Reads | Because |
| --- | --- | --- |
| `2^3^2` | `512` | `^` groups right to left: 2⁹ |
| `(2^3)^2` | `64` | the parentheses go first: 8² |
| `-3^2` | `-9` | `^` binds tighter than unary `-` |
| `-x^2` | `-x^2` | the same rule with a free name: −(x²) |
| `2·3 + 4` | `10` | `·` binds tighter than `+` |
| `2·(3 + 4)` | `14` | the parentheses go first |
| `1/3 + 1/6` | `0.5` | exact: no rounding on the way |
| `∞ + 1` | `∞` | infinity absorbs every finite number |

**Juxtaposition is notation only.** By hand, `2v` and `½gt²` are products, as in any textbook. The language does not accept them ([VII.A](#viia-from-notation-to-language)): in ASCII, `2*t` and `2_t` are one keystroke apart, and people read `a/2v` both ways. Both are errors that name the fix ([VII.G](#viig-diagnostics)). Parentheses after a name always mean a call, so `v(t - x)` calls `v`; the product is `v·(t - x)`.

**Numbers are exact.** Decimal literals are exact rationals, so `0.1 + 0.2` is `0.3`, and a point event at `[0.3ₜ]` is hit exactly:

```isn
tick() {
    [⇒] : 0,
    [0.3ₜ] : 1,
}
```
<sub>Tested by [`ii_f_values`](tests/readme.rs#L308-L344)</sub>

`tick(0.1ₜ + 0.2ₜ)` reads 1. In binary floating point, 0.1 + 0.2 is 0.30000000000000004, where `tick` reads 0, and a sampler stepping by 0.1 passes the event without any error. The native functions `exp`, `sin`, `cos` and `sqrt` are approximate, and their readings say so: `sqrt(4)` reads `≈2`, and `sqrt(2)^2` reads `≈2.000000e0`, not 2.

**Infinity is a coordinate.** `x + ∞ = ∞` for finite *x*, so `xₜ + ∞ₜ` is `∞ₜ`. Expressions with no meaning, such as `−∞ + ∞` and `1/0`, are errors, not special values. `0·∞` is an error for now; that choice is provisional.

**Paths inside values.** Inside a value, `a ⇒ b` is a continuous path over the enclosing finite scope: `a + (b − a)·progress`, where `progress` runs from 0 at the scope's start to 1 at its end. In brackets, the arrow spans the axis; in a value, it moves the value:

```isn
glow() {
    [0ₜ ⇒ 2ₜ] : 0.6 ⇒ 1.0,
}
```
<sub>Tested by [`ii_f_values`](tests/readme.rs#L308-L344)</sub>

| at | `progress` | `glow` |
| --- | --- | --- |
| 0 | 0 | 0.6 |
| 0.5 | 0.25 | 0.7 |
| 1 | 0.5 | 0.8 |
| 2 | 1 | 1 |
| 3 | no value | no value: no scope covers 3 |

`progress` is reserved, like `t`.

<sub>[← I. A first stream](#i-a-first-stream) · [↑ contents](#contents) · [III. Calls, anchors and feedback →](#iii-calls-anchors-and-feedback)</sub>

## III. Calls, anchors and feedback

### III.A. Inputs

```isn
velocity(xₜ, v) {
    [xₜ ⇒] : v,
}

odometer(xₜ, v) {
    [xₜ ⇒] : v·(t - x),
}
```
<sub>Tested by [`iii_a_inputs`](tests/readme.rs#L347-L360)</sub>

An input written with `ₜ` is an **anchor**: the coordinate at which this copy of the stream begins. Inside the stream, the [anchor](#g-anchor)'s bare name is that coordinate as a number, so `t - x` is the distance travelled since the start. Every other input is a value or a stream:

| Call | at 1 | at 2 | at 5 | why |
| --- | --- | --- | --- | --- |
| `velocity(2ₜ, 3)` | no value | 3 | 3 | this copy begins at 2 |
| `velocity(2ₜ, falling)` | no value | `falling` | `falling` | a free name is a value like any other |
| `velocity(0ₜ, t)` | 1 | 2 | 5 | `t` is read at the coordinate being read |
| `odometer(2ₜ, 3)` | no value | 0 | 9 | `t - x` is 0 at the anchor and 3 at 5 |

A bare stream name passes the stream itself, so the callee can read it anywhere; in a value position, a bare stream is read at the current *t*. A stream without inputs is read at a coordinate by calling it: `xs(2ₜ)`, `total(t - 1ₜ)`.

### III.B. Reading behind and ahead

A stream reads its own past, or its future, by calling itself with a shifted anchor. Since `xₜ` is where a copy of the stream starts, `ball(0ₜ + 1ₜ)` is the copy that started one unit later: at every *t* it shows what `ball(0ₜ)` showed one unit earlier. It is 1ₜ **behind**, exactly as f(t − 1) is f delayed. `ball(0ₜ - 1ₜ)` started one unit earlier and is 1ₜ **ahead**. Reading `velocity`:

| *t* | `ball(0ₜ)` | `ball(0ₜ + 1ₜ)`, 1ₜ behind | `ball(0ₜ - 1ₜ)`, 1ₜ ahead |
| --- | --- | --- | --- |
| 1 | `falling` | `falling` | `stopped` |
| 2 | `stopped` | `falling` | `speed` |
| 3 | `speed` | `stopped` | `speed` |
| 4 | `speed` | `speed` | `speed` |

The impact moves one row down in the middle column and one row up in the right one. A shifted call is a pure delay only when everything in the stream is written relative to its anchor, as in `ball`. A scope fixed on the axis, such as `[3ₜ]`, or a value that uses a bare `t`, stays where it is while the anchor moves.

The same construct gives recurrences:

```isn
x(aₜ) {
    [aₜ ⇒ aₜ + 1ₜ] : 1,
    [aₜ + 1ₜ ⇒] : x(aₜ + 1ₜ)/2 + 1,
}
```
<sub>Tested by [`iii_b_recurrence`](tests/readme.rs#L378-L385)</sub>

This is xₙ = xₙ₋₁/2 + 1 with x₀ = 1. `x(1ₜ)` reads 1 at 1.5, 3/2 at 2 and 2.5, and 7/4 at 3.5, approaching 2. Unchanged arguments give the earlier self; changed arguments give an evolved state, as `bounce` in [III.D](#iiid-what-never-finishes) passes `v/2` to each bounce.

Whether a self-call finishes depends on which side of the recursive scope its [base](#g-base) lies, not on the sign of the shift:

| Base | Recursive scope | Anchor shift | Result |
| --- | --- | --- | --- |
| at the start | right of the anchor | `+` | finishes |
| at the start | right of the anchor | `-` | moves away from its base: error |
| at the end | left of the anchor | `-` | finishes |
| at the end | left of the anchor | `+` | moves away from its base: error |

A `-` shift is correct when the base lies at the end, as in countdowns, deadlines and backward induction. If no entry written after the recursive one covers part of its scope, a self-call that moves away from its base can never finish. That is an error, and its fix flips the sign ([VIII.G](#viiig-termination)). If a later entry does cover part of the scope, it may stop the chain, so the checker leaves the read to the step [budget](#g-budget) instead. Every other shifted call is legal in both directions—streams are passive, so reading ahead is allowed—and the checker will label it *1ₜ behind* or *1ₜ ahead*. The language never reinterprets a call: the same text means the same thing everywhere.

> [!NOTE]
> The checker does not report the direction error yet. Today, `x` above with its shift flipped to `x(aₜ - 1ₜ)` reads until the host's budget runs out and ends [unfinished](#g-unfinished), like the chains in [III.D.4](#iiid4-chains-that-run-forever).

### III.C. Cycles and running totals

A cycle is a self-call at the end of its period:

```isn
light(xₜ) {
    [xₜ ⇒ xₜ + 30ₜ] : green,
    [xₜ + 30ₜ ⇒ xₜ + 35ₜ] : yellow,
    [xₜ + 35ₜ ⇒ xₜ + 60ₜ] : red,
    [xₜ + 60ₜ ⇒] : light(xₜ + 60ₜ),
}
```
<sub>Tested by [`iii_c_cycles_and_totals`](tests/readme.rs#L388-L398)</sub>

`light(0ₜ)` reads `green` at 0, `yellow` at 31, `red` at 59, `green` at 60 and `red` at 1000.

A running total needs no anchor. It shifts the coordinate instead: the base first, then a step that reads one unit earlier.

```isn
total() {
    [⇒] : 0,
    [0ₜ ⇒] : total(t - 1ₜ) + xs(t),
}
```
<sub>Tested by [`iii_c_cycles_and_totals`](tests/readme.rs#L388-L398) · [`v_patterns`](tests/readme.rs#L491-L523)</sub>

Over the list `xs` from [II.B](#iib-streams-and-scopes), `total` reads 3, 4, 8, 9 and 14 at 0 through 4. At 5 it is an error, because `xs` has no value there: the gap is reported, not treated as zero. Between whole numbers `xs` has no value either, so `total` is read at whole numbers.

### III.D. What never finishes

A read either answers or says why it cannot. Five shapes of definition cannot answer. Three of them are caught as errors that point at the line responsible. The other two run until the host's step budget runs out, and the reading says so.

| Shape | Example | The reading | The fix |
| --- | --- | --- | --- |
| [a stream reads itself at the same coordinate](#iiid1-same-instant-loops) | `a` | error, at the read | an entry above the read, or a shifted read |
| [a chain of reads with no base](#iiid2-missing-bases) | `m` | error, naming the gap | a base the chain can reach |
| [a loop through other streams](#iiid3-loops-through-other-streams) | `p` and `q` | error, naming the stream | the same as for `a` |
| [a chain that runs away from every base](#iiid4-chains-that-run-forever) | `ping` and `pong` | unfinished | a base ahead of the chain |
| [infinitely many steps in finite time](#iiid5-accumulation) | `drop` | unfinished | a rest scope |

> [!IMPORTANT]
> An error is a finding: the reader saw the loop or the gap. *Unfinished* is not a finding. The reader only ran out of steps, and a larger budget might still finish. ISN never iterates implicitly, solves equations or caps recursion at a depth of its own choosing.

#### III.D.1. Same-instant loops

```isn
a() {
    [⇒] : a(t) + 1,
}
```
<sub>Tested by [`iii_d_1_same_instant_loops`](tests/readme.rs#L401-L407)</sub>

`a` asks for its own value at the coordinate it is defining, and no entry above line 2 can answer ([II.C](#iic-later-wins-per-key)). The reading is the same error at every coordinate:

```text
error: `a` reads itself at the coordinate it is defining
 --> loop.isn:2:11
  |
2 |     [⇒] : a(t) + 1,
  |           ^^^^ same coordinate, and no entry above line 2
  |
  = note: a read at the same coordinate sees only the entries above it
```
<sub>Tested by [`iii_d_1_same_instant_loops`](tests/readme.rs#L401-L407)</sub>

Read as an equation, a = a + 1 has no solution; a = a has every number as a solution, and a = a² has two. A loop at one coordinate can have none, one or many, so the core refuses all of them. Solving such loops belongs in a library, never in the core. There are two fixes. Put an entry above the read, as `boost` does in [II.C](#iic-later-wins-per-key), or read another coordinate and give the chain a base, as in III.D.2.

#### III.D.2. Missing bases

A read at another coordinate is a step in a chain. The chain has to end at a base:

```isn
m() {
    [0ₜ ⇒] : m(t - 1ₜ) + 1,
}
```
<sub>Tested by [`iii_d_2_missing_bases`](tests/readme.rs#L410-L421)</sub>

Read at 3, `m` steps back to 2, 1, 0 and then −1, where no scope covers it. The read fails, and the error names the gap the chain fell into:

```text
error: `m(t - 1ₜ)` has no value here
 --> m.isn:2:14
  |
2 |     [0ₜ ⇒] : m(t - 1ₜ) + 1,
  |              ^^^^^^^^^ no value
  |
  = note: `m` has no value at -1: no scope covers it
  = note: arithmetic on no value is an error; a gap is never treated as zero
```
<sub>Tested by [`iii_d_2_missing_bases`](tests/readme.rs#L410-L421)</sub>

One line written above the step is the base:

```isn
count() {
    [⇒] : 0,
    [0ₜ ⇒] : count(t - 1ₜ) + 1,
}
```
<sub>Tested by [`iii_d_2_missing_bases`](tests/readme.rs#L410-L421)</sub>

```mermaid
flowchart LR
    subgraph m["m, read at 3"]
        direction LR
        m3["3"] --> m2["2"] --> m1["1"] --> m0["0"] --> mg["−1<br/>no scope: error"]
    end
    subgraph count["count, read at 3"]
        direction LR
        c3["3"] --> c2["2"] --> c1["1"] --> c0["0"] --> cb["−1<br/>line 2: 0"]
    end
```

| at | `m` | `count` | why |
| --- | --- | --- | --- |
| −1 | no value | 0 | `m` has no scope there; `count` has its base |
| 0 | error | 1 | one step back reaches −1 |
| 2.5 | error | 3 | 2.5, 1.5, 0.5, −0.5: a chain keeps its fraction |
| 3 | error | 4 | four steps, then the base |
| 100 | error | 101 | a hundred steps, each one a read |

> [!WARNING]
> A gap is never zero. Were it zero, `m` would read 1 at 0, and the missing base would go unnoticed. Arithmetic on no value is an error.

#### III.D.3. Loops through other streams

A loop need not stay inside one stream:

```isn
p() {
    [⇒] : q(t),
}

q() {
    [⇒] : p(t),
}
```
<sub>Tested by [`iii_d_3_loops_through_other_streams`](tests/readme.rs#L424-L428)</sub>

Reading `p` needs `q` at the same coordinate, which needs `p`. It is the loop of III.D.1, spread over two streams, and it is the same error, raised at the stream that closes the loop:

```text
error: a loop at one coordinate: reading `p` at 0 needs itself
 --> pq.isn:1:1
  |
1 | p() {
  | ^ this stream
```
<sub>Tested by [`iii_d_3_loops_through_other_streams`](tests/readme.rs#L424-L428)</sub>

#### III.D.4. Chains that run forever

Shift the reads, and the loop becomes a chain that never closes:

```isn
ping() {
    [⇒] : pong(t + 1ₜ),
}

pong() {
    [⇒] : ping(t + 1ₜ),
}
```
<sub>Tested by [`iii_d_4_chains_that_run_forever`](tests/readme.rs#L431-L444)</sub>

`ping` at 0 needs `pong` at 1, `ping` at 2, and so on without end. No coordinate repeats, so this is not a loop, and in general no checker can tell a chain that never ends from one that ends further on ([VIII.I](#viiii-two-counters)). The reader stops when the host's budget runs out, and the reading is *unfinished after 2001 steps*: not a value, and not an error. The fix is a base ahead of the chain, written after the entry it overrides:

```isn
ping() {
    [⇒] : pong(t + 1ₜ),
    [10ₜ ⇒] : done,
}

pong() {
    [⇒] : ping(t + 1ₜ),
}
```
<sub>Tested by [`iii_d_4_chains_that_run_forever`](tests/readme.rs#L431-L444)</sub>

| at | reading | why |
| --- | --- | --- |
| 0, 0.5, 9.5 | `done` | the chain climbs until `ping` is read at 10 or later |
| 10 | `done` | line 3 answers at once |
| −2000 | unfinished | the base is 2010 steps away; the budget here is 2000 |

The last row is the budget at work, not a fault in `ping`. A host that allows more steps reads `done` there too.

#### III.D.5. Accumulation

A ball dropped from 4.9, bouncing with half its speed each time:

```isn
g: 9.8

drop() {
    [0ₜ ⇒ 1ₜ] : 4.9 - g·t²/2,
    [1ₜ ⇒] : bounce(1ₜ, 4.9),
    [3ₜ ⇒] : 0,
}

bounce(xₜ, v) {
    [xₜ ⇒ xₜ + (2·v/g)ₜ] : v·(t - x) - g·(t - x)²/2,
    [xₜ + (2·v/g)ₜ ⇒] : bounce(xₜ + (2·v/g)ₜ, v/2),
}
```
<sub>Tested by [`iii_d_5_accumulation`](tests/readme.rs#L447-L461)</sub>

| *t* | Height | Phase |
| --- | --- | --- |
| 0.5 | 147/40 = 3.675 | the drop |
| 1.5 | 49/40 = 1.225 | bounce 1 |
| 2.25 | 49/160 = 0.30625 | bounce 2 |
| 2.9 | 147/32000 ≈ 0.0046 | bounce 5 |
| 2.999 | 8967/81920000000 ≈ 1.1 × 10⁻⁷ | bounce 11 |
| 3 and later | 0 | the rest scope |

Each bounce lasts half as long as the one before, so the bounces accumulate at t = 1 + (1 + 1/2 + 1/4 + …) = 3. Without the rest scope `[3ₜ ⇒] : 0`, a read at 3 would have to pass infinitely many bounces, and it ends unfinished. Written last, the rest scope wins from 3 onward by order alone. This is Zeno's paradox as a program; [VIII.G](#viiig-termination) shows why no read at 3 can finish without the rest scope.

<sub>[← II. Primitives](#ii-primitives) · [↑ contents](#contents) · [IV. Free names and units →](#iv-free-names-and-units)</sub>

## IV. Free names and units

A name that is bound nowhere is a **free input**. It is neither an error nor a placeholder: like a letter in a formula, it is an input of the description. Readings keep it as a symbol, as in `velocity: falling` or `falling + 1`, until something binds it, and binding some names gives a partly numeric answer. This is why the ball in [I](#i-a-first-stream) runs as written. With two bindings added,

```isn
falling: -9.8·t
stopped: 0
```
<sub>Tested by [`iv_free_names_and_units`](tests/readme.rs#L464-L488)</sub>

| *t* | `ball(0ₜ)` |
| --- | --- |
| 1 | `{ velocity: -9.8 }` |
| 1.5 | `{ velocity: -14.7 }` |
| 2 | `{ velocity: 0, mass: empty }` |
| 3 | `{ velocity: speed, mass: empty }` |

**A free boundary gives a conditional reading.** If the ball falls for `dropₜ` instead of `2ₜ`, then at 3 it reads `falling` when drop > 3, `stopped` when drop = 3 and `speed` when drop < 3. The reader derives that split by comparing scope ends with the free name in place of a number. Where the ends are not linear in one free name, it reports only that the reading depends on `drop`. The same move turns a vague end into a precise condition:

```isn
patient(rₜ) {
    [⇒] : well,
    [3ₜ ⇒ rₜ] : sick,
}
```
<sub>Tested by [`iv_free_names_and_units`](tests/readme.rs#L464-L488)</sub>

On day 100, `patient` reads `well` for r = 10 or 50 and `sick` for r = 100 or 200: exactly when r ≥ 100. Written with `undefinedₜ` in place of `rₜ`, it would read `undefined` on every day from 3 on.

A free name one edit away from a defined name, such as `fallng`, is specified as a warning: a likely typo ([VII.G](#viig-diagnostics)).

**Units are free names too.** `m`, `s` and `N` multiply and divide like any other names, so `(3·m/s)·(2·s)` reads `6·m`. Adding unlike units has no simpler form: `3·m + 2·s` stays as written, and the checker is specified to warn of the mismatch. A binding converts:

```isn
lbf: 4.448222·N
```
<sub>Tested by [`iv_free_names_and_units`](tests/readme.rs#L464-L488)</sub>

With it, `10·lbf·s + 5·N·s` reads `49.48222·N·s`. That one conversion is the Mars Climate Orbiter loss of 1999: ground software reported thruster impulse in pound-force seconds where newton-seconds were expected, and the resulting trajectory errors built up over the cruise until the spacecraft was lost on arrival at Mars. Open: `m` for metre collides with `m` for mass.

<sub>[← III. Calls, anchors and feedback](#iii-calls-anchors-and-feedback) · [↑ contents](#contents) · [V. Patterns →](#v-patterns)</sub>

## V. Patterns

Patterns are not features. Each one below is ordinary ISN, built from the primitives above; the standard library names the common ones and is written in ISN itself, so every helper can be read and stepped like user code. Cycles ([III.C](#iiic-cycles-and-running-totals)) and rest scopes ([III.D](#iiid-what-never-finishes)) are patterns too.

### V.A. Comparisons instead of `if`

A physical body never pauses mid-trajectory to evaluate an inequality. ISN has no `if`, no comparison operator and no booleans. A comparison is a scope read at a value:

```isn
below40() {
    [⇒] : 0,
    [⇒ 40ₜ] : 1,
}

under40() {
    [⇒] : 0,
    [⇒ 40ₜ] : 1,
    [40ₜ] : 0,
}
```
<sub>Tested by [`v_patterns`](tests/readme.rs#L491-L523)</sub>

`below40(cₜ)` reads 1 exactly when c ≤ 40. The point written last makes `under40(cₜ)` read 1 exactly when c < 40. ISN needs no open brackets: [VIII.H](#viiih-comparisons-are-exact) shows that closed scopes and order express any finite union of intervals exactly.

Tagging a stream's output with `ₜ` turns it into a coordinate. Then a decision is a stream read at another stream's value:

```isn
mode() {
    [⇒] : cruise,
    [⇒ 40ₜ] : descent,
}
```
<sub>Tested by [`v_patterns`](tests/readme.rs#L491-L523)</sub>

`mode(alt(t)ₜ)` reads `descent` exactly when the altitude is at most 40, and the scope that won is the reason: *`descent`, because alt(t) lies in `[⇒ 40ₜ]`*.

### V.B. Arithmetic helpers

```isn
abs(x) {
    [⇒] : (x²)^0.5,
}

max(a, b) {
    [⇒] : (a + b + abs(a - b))/2,
}

min(a, b) {
    [⇒] : (a + b - abs(a - b))/2,
}

clamp(x, lo, hi) {
    [⇒] : min(max(x, lo), hi),
}

outside(x, lo, hi) {
    [⇒] : abs(x - clamp(x, lo, hi)),
}

zero() {
    [⇒] : 0,
    [0ₜ] : 1,
}
```
<sub>Tested by [`v_patterns`](tests/readme.rs#L491-L523)</sub>

Each is exact on rationals: x² is a perfect square, so its square root is exact. `outside` reads 0 inside [lo, hi] and the distance to it outside, which makes an envelope check one stream. `zero(dₜ)` reads 1 exactly when d = 0.

### V.C. Logic as arithmetic

With 0 for false and 1 for true, logic is arithmetic:

```isn
eq(a, b) {
    [⇒] : zero((a - b)ₜ),
}

not(p) {
    [⇒] : 1 - p,
}

breaks(p, q) {
    [⇒] : p·(1 - q),
}
```
<sub>Tested by [`v_patterns`](tests/readme.rs#L491-L523)</sub>

*And* is `p·q`; *or* is `p + q - p·q`. `breaks(p, q)` reads 1 exactly when *p* holds and *q* does not: when *p implies q* is broken.

### V.D. Events

An event is a point scope:

```isn
pulse(aₜ) {
    [⇒] : 0,
    [aₜ] : 1,
}
```
<sub>Tested by [`v_d_events`](tests/readme.rs#L526-L537)</sub>

`pulse(2ₜ)` reads 1 at 2 and 0 everywhere else. A chain of events is a chain of anchors: an entry at `[aₜ + 2ₜ]` happens two units after `aₜ`, wherever `aₜ` lands.

```isn
launch(aₜ) {
    [⇒] : waiting,
    [aₜ] : ignition,
    [aₜ + 2ₜ] : liftoff,
}
```
<sub>Tested by [`v_d_events`](tests/readme.rs#L526-L537)</sub>

| at | `launch(5ₜ)` |
| --- | --- |
| 4 | `waiting` |
| 5 | `ignition` |
| 6 | `waiting` |
| 7 | `liftoff` |

An event that never happens sits at ∞ₜ. `pulse(∞ₜ)` reads 0 and `launch(∞ₜ)` reads `waiting` at every finite coordinate. Left free, the anchor gives every case at once ([IV](#iv-free-names-and-units)). Read at 7, `launch(aₜ)` is:

| when | reads |
| --- | --- |
| a < 5 | `waiting` |
| a = 5 | `liftoff` |
| 5 < a < 7 | `waiting` |
| a = 7 | `ignition` |
| a > 7 | `waiting` |

### V.E. Running totals and windows

`total` in [III.C](#iiic-cycles-and-running-totals) sums one fixed list. Taking the stream as an input sums any of them:

```isn
running(f, aₜ) {
    [aₜ ⇒ aₜ + 1ₜ] : f(aₜ),
    [aₜ + 1ₜ ⇒] : f(aₜ) + running(f, aₜ + 1ₜ),
}
```
<sub>Tested by [`v_patterns`](tests/readme.rs#L491-L523) · [`vii_g_errors_found_by_a_read`](tests/readme.rs#L596-L605)</sub>

`running(xs, 0ₜ)` reads 3, 4, 8, 9 and 14 at 0 through 4, and 8 at 2.5; at 5, `xs` has no value and the read is an error. `f` is passed by name, so `f(aₜ)` reads it at the anchor.

A sliding window is a difference of totals:

```isn
window3() {
    [⇒] : total(t) - total(t - 3ₜ),
}
```
<sub>Tested by [`v_patterns`](tests/readme.rs#L491-L523)</sub>

`window3` reads 8 at 2 and 10 at 4.

### V.F. Lists and families

A list's length is not a value stored anywhere; it is a question about the list's scopes, which the planned coverage [query](#g-query) answers ([VII.F](#viif-queries)). A family is one stream per value of an input:

```isn
star(k) {
    [⇒] : {
        x: sx(kₜ),
        y: sy(kₜ) + 0.1·t,
    },
}
```
<sub>Tested by [`v_patterns`](tests/readme.rs#L491-L523)</sub>

`star(k)` places star *k* at the *k*-th entries of two lists, `sx` and `sy`, drifting upward with *t*. This is how ISN gets a second dimension without a second axis.

### V.G. State machines

A turnstile: 0 is locked, 1 unlocked. A coin unlocks it, a push locks it, and otherwise it keeps its state.

```isn
coin() {
    [⇒] : 0,
    [2ₜ] : 1,
}

push() {
    [⇒] : 0,
    [4ₜ] : 1,
}

turnstile() {
    [⇒] : 0,
    [1ₜ ⇒] : coin(t) + (1 - coin(t))·(1 - push(t))·turnstile(t - 1ₜ),
}
```
<sub>Tested by [`v_patterns`](tests/readme.rs#L491-L523)</sub>

Read at whole ticks, `turnstile` reads 0 at 1, 1 at 2 and 3, and 0 at 4 and 5. The state is the stream's own value one tick earlier; the transitions are arithmetic on 0 and 1.

### V.H. Requirement monitors

A requirement becomes a stream that reads 1 wherever it is broken:

```isn
engine_off() {
    [⇒] : 0,
    [landedₜ ⇒] : engine(t),
}
```
<sub>Tested by [`v_patterns`](tests/readme.rs#L491-L523)</sub>

*After landing, the engine is off*: `engine_off` reads 1 wherever the engine runs after `landed`, a free name until bound. A monitor is an ordinary stream, with readings, provenance and [diagnostics](#g-diagnostic) like any other. When two requirements set the same output, ISN settles the overlap silently by order, as it settles any overlap; the requirements [profile](#g-profile) turns such overlaps into errors ([VII.H](#viih-profiles)).

[fret_fsm.isn](examples/fret_fsm.isn) writes the 13 requirements of the finite-state-machine case study in NASA's FRET this way, each a condition with one of three timings: *always*, *for 5 ticks* or *within 5 ticks*. Each monitor agrees with the past-time formula FRET generates for it, checked three ways. Every condition agrees on a representative of every class of input values its comparisons with constants can tell apart. Every timing agrees on every sequence of condition values up to the length at which two machines of their sizes must differ, if they differ at all. Every whole monitor agrees on every trace of length 1 to 3.
<sub>Tested by [`fret_fsm_conditions_agree_with_fret`](tests/demos.rs#L858-L878) · [`fret_fsm_timings_agree_with_fret`](tests/demos.rs#L881-L928) · [`fret_fsm_monitors_agree_with_fret_on_every_short_trace`](tests/demos.rs#L937-L967)</sub>

<sub>[← IV. Free names and units](#iv-free-names-and-units) · [↑ contents](#contents) · [VI. Shorthands →](#vi-shorthands)</sub>

## VI. Shorthands

The first draft of this document wrote the ball with helper streams. The long form below is that draft, with the impact moved last:

```isn
velocity(xₜ, v) {
    [xₜ ⇒ xₜ + ∞ₜ] : v,
}

mass(xₜ, m) {
    [xₜ ⇒ xₜ + ∞ₜ] : m,
}

ball(xₜ) {
    [xₜ ⇒ xₜ + 2ₜ] : {
        velocity(xₜ, falling),
    },
    [xₜ + 2ₜ ⇒ xₜ + ∞ₜ] : {
        velocity(xₜ, speed),
        mass(xₜ, empty),
    },
    [xₜ + 2ₜ] : {
        velocity(xₜ, stopped),
    },
}
```
<sub>Tested by [`vi_the_long_form_reads_like_the_short_form`](tests/readme.rs#L540-L549)</sub>

It reads exactly like the short form in [I](#i-a-first-stream), at every coordinate, for every finite anchor. Each step from one to the other is a shorthand, and the checker will offer each as a hint only when the rewrite provably changes no reading:

| Long form | Short form | Holds when |
| --- | --- | --- |
| `[xₜ ⇒ xₜ + ∞ₜ]` | `[xₜ ⇒]` | *x* is finite |
| `[−∞ₜ ⇒ ∞ₜ]` | `[⇒]` | always |
| `[aₜ ⇒ aₜ]` | `[aₜ]` | *a* is not the keyword `undefined`: `[undefinedₜ]` is the catcher of [II.D](#iid-gaps-undefined-and-the-terminal-sink) |
| a stream whose one entry is `[⇒] : v` | `name: v` | always: this defines the shorthand |
| `velocity(aₜ, v)` in a block, where `velocity` is `[xₜ ⇒] : v` | `velocity: v` | *a* lies at or before the start of the enclosing scope |
| `[a ⇒ b] : v`, then `[b ⇒ c] : v` | `[a ⇒ c] : v` | the two are adjacent, with *a* ≤ *b* ≤ *c*, and *v* uses neither `progress`, directly or through a call with inputs, nor a read of its own stream at the same coordinate |

[VIII.F](#viiif-hints-preserve-readings) proves each row, and shows that no condition can be dropped. The wrapper row is the subtle one. Inside `[xₜ ⇒ xₜ + 2ₜ]`, `velocity(xₜ + 1ₜ, falling)` reads `{}` at x + 0.5, while `velocity: falling` reads `{ velocity: falling }` there; the hint must not fire, and does not.

**The `xₜ: 1` trap.** `name: value` defines a name, and a definition name takes no subscript. `xₜ: 1` is therefore an error, not a point: the point is `[xₜ] : 1`.

<sub>[← V. Patterns](#v-patterns) · [↑ contents](#contents) · [VII. The language →](#vii-the-language)</sub>

## VII. The language

### VII.A. From notation to language

The notation is what a person writes on paper or a whiteboard. The language is the same text with every ambiguity removed, so a machine can read it. One rule keeps them together:

> **Every program in the language is also notation, and both read it the same way.** The converse fails only where the notation is ambiguous or merely pictorial.

| | Notation (I to VI) | Language (VII) |
| --- | --- | --- |
| Characters | Unicode: `⇒`, `ₜ`, `∞`, `·`, `²` | ASCII, with the Unicode accepted as aliases |
| Products | `·` or juxtaposition: `2v`, `½gt²` | `*` only |
| Powers | superscripts: `t²` | `^`: `t^2`; superscripts accepted |
| Comments | prose around the text | `//` to the end of the line (provisional) |
| Meaning | the same | the same |

| Notation | Language |
| --- | --- |
| `⇒` | `=>` |
| `ₜ` | `_t` |
| `∞` | `inf` |
| `·` | `*` |
| `−` (U+2212) | `-` |
| `²`, `³`, `⁻¹` | `^2`, `^3`, `^-1` |

The language is ASCII so that it can be typed on any keyboard and compared with any diff tool. Editors display it in Unicode, keeping a map back to the source offsets, so a diagnostic points at the same character in either view. The subscript has one consequence for names: since `_t` is the tag, no name may end in `_t`, and `x_t_t` is `x` tagged twice.

### VII.B. Grammar

The grammar lives in [isn.ebnf](isn.ebnf), in W3C EBNF. The text below is the same file; a test keeps the two identical.

```text
/* ISN grammar, in W3C EBNF notation (https://www.w3.org/TR/xml/#sec-notation).
   This file is the source of truth; README section VII.B shows the same text.
   The lexer maps Unicode aliases to ASCII tokens before parsing.
   Whitespace and comments may appear between any two tokens. */

file     ::= item*
item     ::= stream | binding
stream   ::= NAME params? body
binding  ::= NAME ':' value

params   ::= '(' ( param ( ',' param )* ','? )? ')'
param    ::= NAME TAG?

body     ::= '{' ( entry ( ',' entry )* ','? )? '}'
entry    ::= scope ':' value
           | NAME ':' value
           | NAME args

scope    ::= '[' ( sum ( '=>' sum? )? | '=>' sum? ) ']'
value    ::= sum ( '=>' sum )?

sum      ::= product ( ( '+' | '-' ) product )*
product  ::= unary ( ( '*' | '/' ) unary )*
unary    ::= '-' unary | power
power    ::= postfix ( '^' unary )?
postfix  ::= primary ( args | TAG )*
args     ::= '(' ( value ( ',' value )* ','? )? ')'
primary  ::= NUMBER | NAME | 'inf' | 'undefined' | '(' value ')' | body

NUMBER   ::= DIGIT+ ( '.' DIGIT+ )? ( [eE] [+-]? DIGIT+ )?
NAME     ::= START ( START | DIGIT )*   /* not 'inf' or 'undefined'; a trailing '_t' is split off as TAG, repeatedly */
START    ::= [a-zA-Z_] | LETTER
LETTER   ::= [#xC0-#xD6] | [#xD8-#xF6] | [#xF8-#x24F] | [#x391-#x3A9] | [#x3B1-#x3C9] | [#x410-#x44F]
             /* Latin-1 and Latin Extended letters, Greek, Cyrillic; may widen to UAX #31 XID_Start */
DIGIT    ::= [0-9]
TAG      ::= '_t'
COMMENT  ::= '//' [^#xA]*               /* provisional */
```

**Tokens.** The lexer maps each Unicode alias in [VII.A](#viia-from-notation-to-language) to its ASCII token before parsing, keeping source offsets. `inf` and `undefined` are keywords. A trailing `_t` is split off a name as a `TAG`, repeatedly, so `x_t_t` lexes as `x`, `TAG`, `TAG`.

**Layout.** Whitespace is free, with two exceptions. A line break ends a top-level binding unless it falls inside brackets, so a file of bindings needs no separators. A `(` at the start of a line never begins a call, so a parenthesised expression on a new line cannot be swallowed by the line above.

**Static rules** that the grammar alone does not express:

* A block value holds only keyed entries: `name: value` or `name(args)`.
* A definition name takes no subscript: `x_t: 1` is an error ([VI](#vi-shorthands)).
* `t` and `progress` are reserved and cannot be bound.
* A value path `a => b` needs a finite enclosing scope that is not a point.
* There is no juxtaposition: `2v` and `a/2v` are errors with a suggested fix.
* No name ends in `_t`.

### VII.C. Desugaring

Every shorthand is rewritten into a small core before anything else runs. The core has streams, scopes with both ends written, plain values and blocks, and nothing else.

| Written | Core |
| --- | --- |
| `name: v` at top level | a stream `name()` whose one entry is `[=>] : v` |
| `name: v` or `name(args)` in a stream body | an entry `[=>]` whose block holds `name: v` or `name(args)` |
| `key: v` in a block | a child stream `key()` whose one entry is `[=>] : v`, clipped by the entry's scope |
| `key(args)` in a block | the call, clipped by the entry's scope |
| `[a]`, for any *a* but the keyword `undefined` | `[a => a]` |
| `[undefined_t]` | itself: a core scope that covers only a coordinate with no value ([II.D](#iid-gaps-undefined-and-the-terminal-sink)) |
| `[a =>]` | `[a => inf_t]` |
| `[=> b]` | `[-inf_t => b]` |
| `[=>]` | `[-inf_t => inf_t]` |
| `a => b` in a value | `a + (b - a)*progress` |

Two rows of the table apply to the constant `g: 9.8` of [III.D.5](#iiid5-accumulation). Its core is:

```isn
g() {
    [-inf_t => inf_t] : 9.8,
}
```
<sub>Tested by [`vii_c_a_value_is_a_scope_over_every_coordinate`](tests/readme.rs#L552-L558)</sub>

Both read 9.8 at every coordinate, −∞ and ∞ included. Every rule above is a definition, so [desugaring](#g-desugaring) changes no reading. The hints in [VII.G](#viig-diagnostics) run it backwards, and only where [VIII.F](#viiif-hints-preserve-readings) proves the reverse step safe.

### VII.D. How a reading is computed

A reading asks one question: at coordinate `c`, which entry wins? The algorithm in full, before memoisation is tuned:

```text
read(s, c, upto):
    if (s, c, upto) is in the memo:      return the memo entry
    if (s, c, upto) is in progress:      error: a loop at one coordinate
    mark (s, c, upto) in progress
    w = the last of the first `upto` entries of s whose scope covers c
    if there is no w:                    result = no value: a gap at c
    else if entry w holds a block:       for each key k, result[k] = the read of the last child k whose
                                         clipped scope covers c, among the covering blocks that
                                         come after the last covering plain value
    else:                                result = the value of entry w, evaluated at c;
                                         inside it, a read of s at c itself uses upto = w - 1
    unmark (s, c, upto); store result in the memo
    return result, with provenance (s, w)
```

A top-level read is `read(s, c, all)`. Two rules complete it:

* **A value that is only a read passes *no value* through.** `[1_t =>] : bounce(1_t, 4.9)` has no value wherever `bounce` has none, and the reason travels with it.
* **Arithmetic on *no value* is an error.** `total(t - 1_t) + xs(t)` at 5 is an error, because `xs` has no value at 5. A gap is never treated as zero.

A read ends in one of six ways:

| Outcome | Example | What it carries |
| --- | --- | --- |
| a value | `total` at 2 reads 8 | the winning line: `total`, line 3 |
| a gap | `level` at 4 ([VII.G](#viig-diagnostics)) | the stream and coordinate that nothing covers |
| `undefined` | `sensor` at 3.5 ([II.D](#iid-gaps-undefined-and-the-terminal-sink)) | the line that declared it |
| unknown coverage | `ramp` at 3 ([II.D](#iid-gaps-undefined-and-the-terminal-sink)) | the endpoint that has no value |
| an error | `total` at 5 | the expression, and the gap inside it |
| unfinished | `drop` at 3 without its rest scope ([III.D](#iiid-what-never-finishes)) | the step budget that ran out |

Provenance is not a log kept beside the computation. It is the computation: every read is a choice of [winner](#g-winner), and the choices form a tree. Here is the tree for `total` at 2, with `total` written as in [III.C](#iiic-cycles-and-running-totals), its base `[=>] : 0` on line 2 and its step on line 3, and `xs` holding the points for 0, 1 and 2 on lines 2, 3 and 4:

```mermaid
flowchart TD
    a["total at 2 = 8<br/>total, line 3"] --> b["total at 1 = 4<br/>total, line 3"]
    a --> c["xs at 2 = 4<br/>xs, line 4"]
    b --> d["total at 0 = 3<br/>total, line 3"]
    b --> e["xs at 1 = 1<br/>xs, line 3"]
    d --> f["total at -1 = 0<br/>total, line 2: the base"]
    d --> g["xs at 0 = 3<br/>xs, line 2"]
```

Each node is one call of `read`, with the line that won. The recursion stops at the one leaf where line 3's scope `[0_t =>]` no longer covers the coordinate and line 2 wins instead. The *upflow* query in [VII.F](#viif-queries) returns exactly this tree, so the explanation of a value costs no more than the value.

### VII.E. Architecture

The implementation is one pipeline into one object. A front end turns source into core streams. Every tool after that asks the same question, *which entry wins here?*, and differs only in what it does with the answer:

```mermaid
flowchart LR
    src[".isn source"] --> front["lex, parse,<br/>desugar"] --> core["core streams<br/>scopes and values only"]
    core --> win["winner(s, c, key)<br/>last covering scope"]
    win --> read["read<br/>value and provenance"]
    win --> check["check<br/>never-wins, gaps,<br/>overlaps, hints"]
    win --> q["queries<br/>upflow, downflow,<br/>read span, inverse"]
```

A checker that used its own idea of precedence could disagree with the reader. Here it cannot, because there is only one idea of precedence, and the proofs in [VIII](#viii-formal-proofs) are about that one function. VISN and the workbench ([XI](#xi-ecosystem-and-roadmap)) are further branches off the same node.

| Module | Does | State |
| --- | --- | --- |
| `num` | exact rationals with ±∞; meaningless results are errors | built: [src/num.rs](src/num.rs) |
| `sym` | symbolic values: free names and units, which cancel and convert | built: [src/sym.rs](src/sym.rs) |
| `lex` | Unicode aliases to tokens, with source offsets | built: [src/lex.rs](src/lex.rs) |
| `parse` | tokens to a syntax tree, per [isn.ebnf](isn.ebnf) | built: [src/parse.rs](src/parse.rs) |
| `desugar` | shorthands to core ([VII.C](#viic-desugaring)); names, inputs and the static rules of [VII.B](#viib-grammar) | built: [src/desugar.rs](src/desugar.rs) |
| `read` | winners, readings and provenance ([VII.D](#viid-how-a-reading-is-computed)), and cases over free names | built: [src/read.rs](src/read.rs) |
| `diag` | one diagnostic structure, rendered as compiler text or as JSON | built: [src/diag.rs](src/diag.rs) |
| `api` | the boundary for hosts: a JSON request in, a JSON response out ([docs/json.md](docs/json.md)) | built: [src/api.rs](src/api.rs) |
| `check` | warnings, hints and info ([VII.G](#viig-diagnostics)) | planned |
| queries | upflow, downflow, read span, inverse, coverage, ever / never ([VII.F](#viif-queries)) | planned |

`resolve`, a separate stage in the first design, became part of `desugar`: the core it produces already has every name resolved.

* **Exact by default.** Readings are exact rationals. Floating point appears only inside the approximate native functions, and is labelled there.
* **The host owns the budget.** The core never caps recursion on its own. The program that hosts it (the CLI, the workbench, a test) passes a step budget, and an exhausted budget is reported as *unfinished*.
* **Every node keeps its span.** Each token, entry and value records the byte range it came from, so diagnostics, provenance and the Unicode display all point at source text.
* **Output is data.** Readings, diagnostics and the outline of a program serialize to JSON ([docs/json.md](docs/json.md)), so editors and other languages consume them without parsing text. Traces will follow when the queries do.

### VII.F. Queries

Because every reading is a choice of winner, questions about a program are questions about winners. They are queries over the core, not separate analyses. The first is built; the rest are specified here and planned:

| Query | Asks | Example | State |
| --- | --- | --- | --- |
| read | the value at a coordinate, and the line that supplied it | `total` at 2: 8, from line 3 | built: `isn json` |
| upflow | everything a reading depends on | the tree in [VII.D](#viid-how-a-reading-is-computed) | planned |
| downflow | every reading that depends on a line | editing `xs` line 3 changes `total` from 1 on | planned |
| read span | which coordinates of one stream another ever reads | below | planned |
| inverse | where a stream takes a value | `mode` is `descent` exactly where alt ≤ 40 | planned |
| coverage | where a stream has a value | `level`: [0, 3] and [5, ∞] | planned |
| ever / never | whether a stream can ever read a value | below | planned |

*Ever / never* has three answers, never two. **Proven never**, when the scopes rule it out for every input. **Found**, with the coordinate and the provenance of the reading. **Unproven**, with the range that was checked. [VIII.I](#viiii-two-counters) shows that the general question has no algorithm, so the third answer cannot be designed away, and an unproven result is never presented as safe.

**A read span, on a real failure.** In December 1999, NASA lost the Mars Polar Lander. Its touchdown sensors produced false momentary signals when the landing legs deployed. The software recorded them as valid touchdown events, and when touchdown sensing was enabled, at about 40 m above the surface, it shut down the engines. NASA's review named this the probable cause ([NASA lesson 938](https://llis.nasa.gov/lesson/938)). In ISN:

```isn
touched() {
    [=>] : 0,
    [deploy_t =>] : touched(t - 1_t) + sig(t) - touched(t - 1_t)*sig(t),
}

engine() {
    [=>] : 1,
    [enable_t =>] : 1 - touched(t),
}
```

`touched` latches: it is the *or* of its previous value and the sensor `sig` ([V.C](#vc-logic-as-arithmetic)). Ask for the read span of `sig` as seen by `engine` at `enable_t`. The answer is every coordinate from `enable_t` back toward `deploy_t`, one step of 1_t apart, so a transient sampled after leg deployment reaches the engine. Start the latch at `enable_t` instead of `deploy_t`, and the same query returns the single coordinate `enable_t`. The flaw is not hidden in control flow. It is a scope boundary on line 3, and a query points at it.

### VII.G. Diagnostics

Every diagnostic follows one policy, and every one names a line and offers a fix where a fix exists:

| Severity | Means | Example | State |
| --- | --- | --- | --- |
| error | the text has no meaning | `2v` in the language; `-inf + inf` | built |
| warning | the text has a meaning, but probably not the one intended | a declaration that never wins; a gap after the start | planned |
| hint | a simpler spelling that provably reads the same | `[x_t => x_t + inf_t]` to `[x_t =>]` | planned |
| info | a fact worth seeing | free inputs; a call that reads 1_t behind | planned |

> [!NOTE]
> Today the implementation reports errors only. Warnings, hints and info are specified below and are not built yet; until they are, no tool prints them.

**Errors before any read.** `isn check FILE` prints every error a file has before anything is read, and exits with 1 if there is one. The blocks below are its real output, and a test reproduces each:

```text
error: `2v` is not a product in the language
 --> bounce.isn:2:20
  |
2 |     [x_t => x_t + (2v/g)_t] : v*(t - x) - g*(t - x)^2/2,
  |                    ^^ a number followed by a name
  |
  = note: juxtaposition belongs to the notation, not the language
  = help: write `2*v`
```
<sub>Tested by [`vii_g_errors_before_any_read`](tests/readme.rs#L561-L567)</sub>

```text
error: `a/2v` can be read two ways
 --> rate.isn:2:12
  |
2 |     [=>] : a/2v,
  |            ^^^^ a/(2*v), or (a/2)*v?
  |
  = help: write `a/(2*v)` or `(a/2)*v`
```
<sub>Tested by [`vii_g_errors_before_any_read`](tests/readme.rs#L561-L567) · [`xi_a_the_toolchain`](tests/readme.rs#L632-L663)</sub>

```text
error: `a` is defined twice
 --> twice.isn:2:1
  |
1 | a: 1
  | - first defined here
2 | a: 2
  | ^ defined again here
```
<sub>Tested by [`vii_g_errors_before_any_read`](tests/readme.rs#L561-L567)</sub>

Each error has a stable code, which `isn json` returns beside the message:

| Code | Raised by | Example |
| --- | --- | --- |
| `syntax` | text that does not follow [isn.ebnf](isn.ebnf) | `[=>] 1`, with no colon |
| `unknown-character` | a character that is neither ASCII ISN nor one of its aliases | `§` |
| `juxtaposition` | a number followed by a name | `2v` |
| `ambiguous-division` | a division followed by a juxtaposition | `a/2v` |
| `tagged-definition` | a definition name with a subscript | `x_t: 1` ([II.B.3](#iib3-the-name-value-shorthand)) |
| `reserved-name` | binding `t` or `progress` | `t: 1` |
| `defined-twice` | two definitions of one name | `a: 1`, then `a: 2` |
| `duplicate-input` | one input name used twice | `f(a, a)` |
| `scoped-entry-in-block` | a scope inside a block value | `[0_t] : 1` inside `{` and `}` |
| `read` | anything found while reading | the errors below, and [III.D](#iiid-what-never-finishes) |

**Errors found by a read.** Some errors exist only at a coordinate: arithmetic with no meaning, or a call of a number. They are part of the reading, so `isn json` returns them with the reading, as data. Rendered in the same format:

```text
error: `-inf + inf` has no meaning
 --> edge.isn:2:12
  |
2 |     [=>] : -inf + inf,
  |            ^^^^^^^^^^ no value
  |
  = note: -∞ + ∞ has no meaning
```
<sub>Tested by [`vii_g_errors_found_by_a_read`](tests/readme.rs#L596-L605)</sub>

```text
error: `f` is a number and cannot be called
 --> sum.isn:2:26
  |
2 |     [a_t => a_t + 1_t] : f(a_t),
  |                          ^^^^^^ parentheses after a name always mean a call
  |
  = note: to multiply, write `f*(a_t)`
```
<sub>Tested by [`vii_g_errors_found_by_a_read`](tests/readme.rs#L596-L605)</sub>

The second comes from `running` of [V.E](#ve-running-totals-and-windows), called as `running(xs(t), 0_t)`. That passes the number `xs(t)` where `running` expects the stream `xs`, so `f(a_t)` calls a number.

**Planned.** The diagnostics that the checker will add are specified in full, as their output will look. They are folded, because no tool prints them yet.

<details>
<summary>Planned: one error, seven warnings, five hints and two notes</summary>

**An error.** A self-call that moves away from its base ([III.B](#iiib-reading-behind-and-ahead)). Today such a read ends unfinished instead.

```text
error: this self-call moves away from its base
 --> x.isn:3:24
  |
1 | x(a_t) {
2 |     [a_t => a_t + 1_t] : 1,
  |     ------------------ the base
3 |     [a_t + 1_t =>] : x(a_t - 1_t)/2 + 1,
  |                        ^^^^^^^^^ moves the anchor left, away from the base
  |
  = note: line 3 lies right of the anchor, so each call must move right
  = help: flip the sign: `x(a_t + 1_t)`
```

**Warnings.** The program reads, but somewhere it probably says something its author did not mean. The first is the ball of [I](#i-a-first-stream) with the impact written second, as an earlier draft had it.

```text
warning: `velocity: stopped` never wins
 --> ball.isn:6:9
  |
5 |     [x_t + 2_t] : {
6 |         velocity: stopped,
  |         ^^^^^^^^^^^^^^^^^ never wins
...
8 |     [x_t + 2_t =>] : {
9 |         velocity: speed,
  |         --------------- wins at every coordinate line 6 covers
  |
  = note: later wins, so the impact must come after the span it overrides
  = help: move lines 5 to 7 below line 11

warning: `level` has no value between 3 and 5
 --> level.isn:2:13
  |
1 | level() {
2 |     [0_t => 3_t] : 1,
  |             --- covered up to here
3 |     [5_t =>] : 2,
  |      --- and from here
  |
  = note: a read between 3 and 5 has no value
  = help: if the gap is deliberate, say so: `[3_t => 5_t] : undefined` above line 2

warning: `burn` has no value after 5
 --> burn.isn:2:13
  |
1 | burn() {
2 |     [0_t => 5_t] : 1,
  |             ^^^ the last scope ends here
  |
  = help: end with a scope that reaches inf_t, such as `[5_t =>] : 0`

warning: `fallng` is a free name one edit from `falling`
 --> ball.isn:5:19
  |
1 | falling: -9.8*t
  | ------- defined here
...
5 |         velocity: fallng,
  |                   ^^^^^^ free name
  |
  = help: did you mean `falling`?

warning: `undefined` as an endpoint makes coverage unknown
 --> patient.isn:3:13
  |
2 |     [=>] : well,
3 |     [3_t => undefined_t] : sick,
  |             ^^^^^^^^^^^ every reading from 3 on is `undefined`
  |
  = help: if it never ends, omit the end: `[3_t =>]`
  = help: if the end is real but unknown, name it: `[3_t => r_t]`
  = help: if nothing belongs here, leave a gap or declare `: undefined`

warning: the second `_t` does nothing
 --> mode.isn:2:25
  |
2 |     [=>] : mode(alt(t)_t_t),
  |                         ^^ already on the axis
  |
  = help: remove it: `alt(t)_t`

warning: adding `m` to `s`
 --> mix.isn:2:12
  |
2 |     [=>] : 3*m + 2*s,
  |            ^^^^^^^^^ unlike units
  |
  = note: units are free names; the sum stays as written
```

**Hints.** Each is offered only when [VIII.F](#viiif-hints-preserve-readings) proves the rewrite changes no reading. The wrapper hint is offered in `ball` because the scope starts at the call's anchor. It would not be offered for `velocity(x_t + 1_t, falling)` ([VI](#vi-shorthands)).

```text
hint: `[x_t => x_t + inf_t]` is `[x_t =>]`
 --> velocity.isn:2:5
  |
2 |     [x_t => x_t + inf_t] : v,
  |     ^^^^^^^^^^^^^^^^^^^^ same coverage for every finite `x`
  |
  = note: every call of `velocity` in this file passes a finite anchor

hint: `[-inf_t => inf_t]` is `[=>]`
 --> signal.isn:2:5
  |
2 |     [-inf_t => inf_t] : 0,
  |     ^^^^^^^^^^^^^^^^^ the whole parent span

hint: `[2_t => 2_t]` is the point `[2_t]`
 --> flash.isn:3:5
  |
3 |     [2_t => 2_t] : 1,
  |     ^^^^^^^^^^^^ a span of length zero

hint: these two entries are one
 --> hold.isn:2:5
  |
2 |     [0_t => 2_t] : 1,
  |     ^^^^^^^^^^^^^^^^
3 |     [2_t => 5_t] : 1,
  |     ^^^^^^^^^^^^^^^^ same value, touching scopes
  |
  = help: `[0_t => 5_t] : 1`

hint: `velocity(x_t, falling)` is `velocity: falling` here
 --> ball.isn:3:9
  |
2 |     [x_t => x_t + 2_t] : {
  |      --- and the scope starts at `x_t`
3 |         velocity(x_t, falling),
  |         ^^^^^^^^^^^^^^^^^^^^^^ `velocity` only holds `falling` from `x_t` on
```

**Info.** Facts, not complaints.

```text
info: `ball` has free inputs: `falling`, `speed`, `empty`, `stopped`
 --> ball.isn:1:1
  |
1 | ball(x_t) {
  | ^^^^ readings keep them as symbols until they are bound

info: `x(a_t + 1_t)` reads `x` 1_t behind
 --> x.isn:3:22
  |
3 |     [a_t + 1_t =>] : x(a_t + 1_t)/2 + 1,
  |                      ------------ the copy that started 1_t later
```

</details>

### VII.H. Profiles

A profile is a stricter mode for a setting that needs one. It can only reject programs or raise severities; it never changes what a program means, as SPARK restricts Ada and MISRA restricts C.

| Profile | Adds |
| --- | --- |
| strict | every warning is an error |
| requirements | two scopes that set the same output with different values, and overlap, are an error instead of being settled by order |
| flight | every read must finish within a bound computed before running, so look-back is bounded; every free name must be bound |

<sub>[← VI. Shorthands](#vi-shorthands) · [↑ contents](#contents) · [VIII. Formal proofs →](#viii-formal-proofs)</sub>

## VIII. Formal proofs

These are proofs about the specification, not about an implementation. Each section is mechanised in Lean 4 in [proofs/](proofs/), one file per section, using only Lean's standard axioms ([XI.F](#xif-proofs-in-lean)). The Lean proves less than the paper in places, and each section's **Lean** line says where; [proofs/README.md](proofs/README.md) lists what the model leaves out. The Rust reader is not verified. They cover bodies whose values are either all blocks or all plain values; a body that mixes the two is outside them. Each claim is stated in full, and its proof is folded beneath it.

### VIII.A. Definitions

Coordinates are $`\overline{\mathbb{Q}} = \mathbb{Q} \cup \lbrace -\infty, +\infty \rbrace`$, in the usual order. A scope is a closed interval $`[a, b] = \lbrace c \in \overline{\mathbb{Q}} : a \le c \le b \rbrace`$; a point is $`[a, a]`$. After desugaring ([VII.C](#viic-desugaring)), every scope has this form except the catcher `[undefinedₜ]`. That one covers no coordinate in $`\overline{\mathbb{Q}}`$, only a read at a coordinate that has no value, and it is outside these proofs.

A body is a sequence of entries $`E = ((S_1, v_1), \dots, (S_n, v_n))`$, read inside a parent span $`P`$: the whole line at the top level, or the clipped scope of the enclosing entry. The **winner** at $`c`$ is

```math
w_E(c) = \max \lbrace i : c \in S_i \cap P \rbrace
```

and does not exist when the set is empty: a gap. The **prefix** before entry $`w`$ is $`E_{<w} = ((S_1, v_1), \dots, (S_{w-1}, v_{w-1}))`$. The **reading** $`R_E(c)`$ is *no value* when there is no winner; otherwise it is $`v_{w_E(c)}`$ evaluated at $`c`$, where a read of the same stream at $`c`$ itself means $`R_{E_{<w}}(c)`$.

When every value is a block, each key $`k`$ gets a body of its own. $`F_k`$ lists, in entry order, every scope $`T`$ of the child $`k`$ in each $`v_i`$, flattened to $`T \cap S_i \cap P`$ with its value. The block reading at $`c`$ is *no value* when $`w_E(c)`$ does not exist. Otherwise it maps each key $`k`$ for which $`w_{F_k}(c)`$ exists to $`R_{F_k}(c)`$.

**Lean.** [Defs.lean](proofs/IsnProofs/Defs.lean). Inputs are substituted before a read, and the block reading takes the reading of each $`F_k`$ as a parameter.

### VIII.B. One winner

**Claim.** For every body, parent and coordinate, at most one entry wins. A reading that finishes has exactly one value. A plain value has exactly one supplying line; a block has one per key; a gap has none.

<details>
<summary>Proof</summary>

The set $`\lbrace i : c \in S_i \cap P \rbrace`$ is a subset of $`\lbrace 1, \dots, n \rbrace`$. It is finite, so it is empty or has exactly one maximum.

If the reading finishes, its evaluation is a finite tree of reads. Numbers, keywords and free names are fixed, and each value expression is a function of the reads beneath it. By induction on the height of the tree, every read in it has one value. For blocks, apply the same argument to each $`F_k`$. ∎

</details>

**Lean.** [OneWinner.lean](proofs/IsnProofs/OneWinner.lean): `coverSet_empty_or_unique_max`, `Read.det`, `Read.supplier`, `blockRead_one_per_key`, `blockRead_gap`.

### VIII.C. Swapping neighbours

**Claim.** Let $`E'`$ be $`E`$ with entries $`i`$ and $`i+1`$ exchanged, and let

```math
O = S_i \cap S_{i+1} \cap P.
```

At every $`c \notin O`$, $`E`$ and $`E'`$ choose the same entry, and so does every same-coordinate read beneath it. A reading at $`c \notin O`$ can differ only through a read of the stream at some coordinate inside $`O`$. If $`O`$ is empty, $`E`$ and $`E'`$ read the same everywhere. Hence entries whose scopes are pairwise disjoint within $`P`$ may be written in any order.

<details>
<summary>Proof</summary>

Fix $`c \notin O`$. At most one of entries $`i`$ and $`i+1`$ covers $`c`$. The entries covering $`c`$ are the same in $`E`$ and $`E'`$, and their relative order could change only if both $`i`$ and $`i+1`$ covered $`c`$. So the last covering entry is the same entry.

The same holds for the prefix that a same-coordinate read sees. Let the winner be entry $`j`$.

- If $`j < i`$, both prefixes are identical.
- If $`j > i+1`$, both prefixes contain entries $`i`$ and $`i+1`$, exchanged: the claim applies to them at the same $`c`$, by induction on the length of the body.
- If the winner is entry $`i`$, then entry $`i+1`$ does not cover $`c`$. In $`E'`$ the winner sits one place later, and its prefix gains entry $`i+1`$. That entry does not cover $`c`$, so both prefixes have the same covering entries in the same order.
- If the winner is entry $`i+1`$, the argument is symmetric.

Each reading at $`c`$ evaluates the same value expression. It can differ only if it reads the stream at some other coordinate $`c'`$, directly or through other streams; by the same argument, that read differs only if $`c' \in O`$.

If $`O = \varnothing`$, no such $`c'`$ exists, and induction on the evaluation tree gives equal readings everywhere. Any reordering is a sequence of adjacent swaps, as in bubble sort, and when scopes are pairwise disjoint within $`P`$ each of those swaps has $`O = \varnothing`$.

For blocks, the segments that entries $`i`$ and $`i+1`$ contribute to $`F_k`$ lie inside $`S_i \cap P`$ and $`S_{i+1} \cap P`$. They overlap only within $`O`$, so the argument applies key by key. ∎

</details>

**Lean.** [Swap.lean](proofs/IsnProofs/Swap.lean): `swap_same_entry`, `swap_read`, `swap_reads_iff`, `perm_reads_iff`, `swap_blockRead`. Within $`P`$, it proves that the same entries win in any order (`perm_same_entry`), and that a reading is unchanged when no read in it lands in $`O`$ (`swap_read`). Equal readings in any order (`perm_reads_iff`) are proved only for scopes disjoint outright. For blocks, the reading of each key may depend only on the entries covering $`c`$.

### VIII.D. Containment

**Claim.** A child never has a value outside its parent. At any depth of nesting, a key has a value at $`c`$ only if $`c`$ lies in every enclosing scope.

<details>
<summary>Proof</summary>

Every scope in $`F_k`$ has the form $`T \cap S_i \cap P \subseteq S_i \cap P`$, so $`w_{F_k}(c)`$ exists only where some $`S_i \cap P`$ covers $`c`$. A child's own block value is read with the parent $`T \cap S_i \cap P`$. By induction on depth, a key at depth $`d`$ has only scopes inside the intersection of its $`d`$ enclosing scopes. ∎

</details>

**Lean.** [Containment.lean](proofs/IsnProofs/Containment.lean): `child_value_inside`, `containment`.

This is the rule behind `late` in [II.E](#iie-nesting), which reads nothing at 3, however long its child would have run.

### VIII.E. Layers

**Claim.** Write $`E \mathbin{+\!\!+} F`$ for the body $`E`$ followed by the body $`F`$. Then

```math
w_{E \mathbin{+\!\!+} F}(c) = \lvert E \rvert + w_F(c) \quad \text{if } w_F(c) \text{ exists, and } w_E(c) \text{ otherwise.}
```

A later layer changes which entry wins only where it covers. Readings elsewhere can change only through reads of the coordinates it covers. A stream built in layers reads the same however they are grouped, so a library, a project and a user's overrides can be stacked without surprises.

<details>
<summary>Proof</summary>

The covering indices of $`E \mathbin{+\!\!+} F`$ are those of $`E`$ together with those of $`F`$ shifted by $`\lvert E \rvert`$. Every shifted index exceeds every index of $`E`$, so the maximum lies in $`F`$'s part whenever $`F`$ covers $`c`$. Same-coordinate reads see prefixes of the same concatenation, so the formula applies to them too.

Concatenation of sequences is associative: $`(E \mathbin{+\!\!+} F) \mathbin{+\!\!+} G`$ and $`E \mathbin{+\!\!+} (F \mathbin{+\!\!+} G)`$ are the same body, so they have the same readings. ∎

</details>

**Lean.** [Layers.lean](proofs/IsnProofs/Layers.lean): `winner_layer`, `layer_same_entry`, `layer_read`, `layers_assoc`, and `flat_winner_layer` for blocks.

### VIII.F. Hints preserve readings

**Claim.** Each rewrite in the table in [VI](#vi-shorthands) changes no reading when its condition holds, and none of the conditions can be dropped. Merging two adjacent entries with the same value is the rewrite with two conditions, and one counterexample breaks each.

**A same-coordinate self-read.** Each pair below is the long form on the left and its merge on the right:

<table>
<tr>
<td>

```isn
pair() {
    [⇒] : 7,
    [0ₜ ⇒ 1ₜ] : pair(t) + 1,
    [1ₜ ⇒ 2ₜ] : pair(t) + 1,
}
```
<sub>Tested by [`viii_f_the_merge_needs_both_conditions`](tests/readme.rs#L608-L619)</sub>

</td>
<td>

```isn
merged() {
    [⇒] : 7,
    [0ₜ ⇒ 2ₜ] : merged(t) + 1,
}
```
<sub>Tested by [`viii_f_the_merge_needs_both_conditions`](tests/readme.rs#L608-L619)</sub>

</td>
</tr>
</table>

| at | `pair` | `merged` | why |
| --- | --- | --- | --- |
| 0.5 | 8 | 8 | one entry covers 0.5 in each, and it reads line 2 |
| 1 | 9 | 8 | in `pair`, line 4 reads line 3, which reads line 2 |
| 1.5 | 8 | 8 | line 3 of `pair` ends at 1, so line 4 reads line 2 |

**Progress.** A transition `0 ⇒ 1` runs across its own entry's scope ([II.F](#iif-values)), so the length of the scope changes it:

<table>
<tr>
<td>

```isn
split() {
    [0ₜ ⇒ 1ₜ] : 0 ⇒ 1,
    [1ₜ ⇒ 2ₜ] : 0 ⇒ 1,
}
```
<sub>Tested by [`viii_f_the_merge_needs_both_conditions`](tests/readme.rs#L608-L619)</sub>

</td>
<td>

```isn
joined() {
    [0ₜ ⇒ 2ₜ] : 0 ⇒ 1,
}
```
<sub>Tested by [`viii_f_the_merge_needs_both_conditions`](tests/readme.rs#L608-L619)</sub>

</td>
</tr>
</table>

| at | `split` | `joined` | why |
| --- | --- | --- | --- |
| 0.5 | 0.5 | 0.25 | halfway through a scope of 1; a quarter of the way through a scope of 2 |
| 1 | 0 | 0.5 | line 3 of `split` wins at 1 and starts again from 0 |
| 1.5 | 0.5 | 0.75 | halfway through line 3 of `split`; three quarters of the way through `joined` |

<details>
<summary>Proof</summary>

**Infinite end.** `[xₜ ⇒]` desugars to $`[x, +\infty]`$. For finite $`x`$, $`x + \infty = +\infty`$, so the two scopes are equal. For $`x = -\infty`$ the long form computes $`-\infty + \infty`$, an error, while the short form covers everything. The condition is therefore needed.

**Whole span, point, named constant.** Each short form desugars to exactly the long form ([VII.C](#viic-desugaring)), so the cores are identical. For the point, this holds for every *a* except the keyword `undefined`: `[undefinedₜ]` is a core scope of its own, while `[undefinedₜ ⇒ undefinedₜ]` has unknown coverage.

**Wrapper.** Let `velocity` be `[xₜ ⇒] : v`, called as `velocity(aₜ, v)` in a block entry with scope $`S`$ inside $`P`$. The call contributes to $`F_{\text{velocity}}`$ the scope $`[a, +\infty] \cap S \cap P`$ with value $`v`$. The shorthand `velocity: v` contributes $`[-\infty, +\infty] \cap S \cap P = S \cap P`$ with the same value. The two are equal exactly when $`S \cap P \subseteq [a, +\infty]`$: when $`a`$ lies at or before the start of $`S \cap P`$, or $`S \cap P`$ is empty. Inside `[xₜ ⇒ xₜ + 2ₜ]`, `velocity(xₜ + 1ₜ, falling)` has $`a = x + 1`$, so at $`x + 0.5`$ the call gives `{}` and the shorthand gives `{ velocity: falling }`.

**Merge.** Replace entries $`i`$ and $`i+1`$, `[a ⇒ b] : v` and `[b ⇒ c] : v` with $`a \le b \le c`$, by one entry `[a ⇒ c] : v` at position $`i`$. Since $`[a, b] \cup [b, c] = [a, c]`$, the merged entry covers exactly what the pair covered. Later entries move up one place but keep their order. So at every coordinate, the winner is the same entry, or the merged entry where one of the pair won.

The value $`v`$ is evaluated at the same coordinate, so it is the same unless it depends on which entry holds it. There are two ways it can:

- through `progress`, which is measured across the entry's own scope, directly or in a call with inputs, which inherits that scope;
- through a same-coordinate self-read, which sees the prefix before its entry. Entry $`i+1`$'s prefix contains entry $`i`$; the merged entry's prefix does not.

Excluding both leaves equal readings. The counterexamples above show that each exclusion is needed. ∎

</details>

**Lean.** [Hints.lean](proofs/IsnProofs/Hints.lean): one theorem per row, `merge_reads_iff` for the merge, and `self_read_needed` and `progress_needed` for the counterexamples. `adjacency_needed` shows that the merge needs $`a \le b \le c`$, and `progress_through_call` that `progress` in a called stream counts. The catcher `[undefinedₜ]` is not modelled, and the wrapper is proved for a key reading that depends only on the entries covering $`c`$.

### VIII.G. Termination

Let a stream read itself from an entry whose scope starts at a finite $`b`$. A **shifted** self-read moves a finite coordinate $`c`$ a fixed step $`\delta > 0`$ toward that start. It either reads at $`c - \delta`$, as `total` does, or calls a copy whose recursive scope starts at $`b + \delta`$, as `x(aₜ)` does in [III.B](#iiib-reading-behind-and-ahead). Either way, the distance $`c - b`$ shrinks by $`\delta`$. Define

```math
\rho(c) = \max\left(0,\ \left\lfloor \frac{c - b}{\delta} \right\rfloor + 1\right).
```

**Claim.** Suppose no cycle of reads passes through more than one stream, and in every stream, every self-read is either shifted, or made at the same coordinate from entry $`w`$, seeing only the first $`w - 1`$ entries. Then every read finishes. Every chain of nested self-reads has length at most $`(\rho(c) + 1)(n + 1)`$, where $`n`$ is the number of entries. When each self-read passes its value arguments unchanged, the memo also bounds the number of distinct self-reads by the same figure.

<details>
<summary>Proof</summary>

Attach to each self-read the pair $`(\rho, \mathit{upto})`$.

- A shifted read lowers $`\rho`$ by exactly one, since $`\lfloor (c - b - \delta)/\delta \rfloor = \lfloor (c - b)/\delta \rfloor - 1`$. When $`\rho = 0`$, the recursive scope does not cover $`c`$, so the recursive entry cannot win and makes no further shifted read.
- A same-coordinate read keeps $`\rho`$ and lowers $`\mathit{upto}`$ from at least $`w`$ to $`w - 1`$.

Both steps decrease the pair in lexicographic order. The pairs reachable from $`(\rho(c), n)`$ are $`(\rho', u)`$ with $`0 \le \rho' \le \rho(c)`$ and $`0 \le u \le n`$, so a strictly decreasing chain of them has at most $`(\rho(c) + 1)(n + 1)`$ steps.

Each value expression contains finitely many reads, so the tree of reads below any read branches finitely. Every branch through self-reads is finite, as just shown. Every read of another stream finishes, by induction along the streams, which is possible because no cycle passes through two of them. A finitely branching tree whose branches are all finite is finite (König's lemma), so the read finishes.

If value arguments never change, then $`\rho'`$ fixes the coordinate or the anchor, and $`u`$ the prefix. So each pair names one memo entry, and the memo evaluates each entry once. ∎

</details>

**Lean.** [Termination.lean](proofs/IsnProofs/Termination.lean): `terminates`, `chain_bound`, with steps of at least $`\delta`$ and with $`n`$ bounding the entries of every copy. The memo bound is not mechanised. `m_never` ($`b = -\infty`$) and `x_never` ($`c = +\infty`$) are reads that never finish, which is why $`b`$ and $`c`$ must be finite.

Four consequences shape the language:

* **Moving away never finishes.** Suppose each call increases $`c - b`$, and no entry written after the recursive one covers part of its scope. Then the recursive entry wins everywhere in its scope, every read lands back inside it, and the base is never reached. This is the error in [III.B](#iiib-reading-behind-and-ahead), which the checker does not report yet. It depends on which side of the recursive scope the base lies, not on the sign of the shift. Without the second condition, a later entry can stop the chain, so no error is reported.
* **Shrinking steps need a rest scope.** The anchors of `bounce` are $`1 + 2(1 - 2^{-m})`$, which approach 3. A read at 3 or later lies in every copy's recursive scope and passes infinitely many anchors, so no measure exists. This is why `drop` ends with `[3ₜ ⇒] : 0` ([III.D.5](#iiid5-accumulation)).
* **Cycles through several streams need their own measure.** If `ping` reads `pong(t + 1ₜ)` and `pong` reads `ping(t + 1ₜ)`, neither stream reads itself, yet the pair never finishes ([III.D.4](#iiid4-chains-that-run-forever)). A loop at one coordinate is caught as an error ([III.D.3](#iiid3-loops-through-other-streams)). Any other cycle needs a measure across the whole cycle; without one, the step budget applies.
* **Computed steps fall back to the budget.** When $`\delta`$ is computed during the read, as `2·v/g` is, the claim holds only given a positive lower bound on it. Without one, tools rely on the host's step budget ([VII.E](#viie-architecture)).

### VIII.H. Comparisons are exact

**Claim.** For every finite union $`U`$ of intervals in $`\overline{\mathbb{Q}}`$ (open, closed, half-open or single points), some stream with only closed scopes reads 1 exactly on $`U`$ and 0 everywhere else. Write, in this order:

1. `[⇒] : 0`;
2. for each interval of $`U`$, its closure with value 1;
3. `[pₜ] : 0` for each $`p`$ in $`\overline{U} \setminus U`$.

<details>
<summary>Proof</summary>

The closure $`\overline{U}`$ is the union of the closures of $`U`$'s intervals, so $`\overline{U} \setminus U`$ contains only endpoints and is finite.

- **$`c \notin \overline{U}`$.** Only the base covers $`c`$, so the stream reads 0.
- **$`c \in \overline{U} \setminus U`$.** A point entry covers $`c`$ and comes after every other entry, so the stream reads 0.
- **$`c \in U`$.** Some closure covers $`c`$, and no point entry does, because the points all lie outside $`U`$. The last covering entry has value 1, so the stream reads 1. ∎

</details>

**Lean.** [Comparisons.lean](proofs/IsnProofs/Comparisons.lean): `comparisons_exact_iff`.

`under40` in [V.A](#va-comparisons-instead-of-if) is the case $`U = [-\infty, 40)`$. This is why ISN needs no open brackets.

### VIII.I. Two counters

**Claim.** Without a step budget, ISN can simulate any two-counter machine. So no algorithm decides, for every stream, whether it ever reads *no value*.

Take a machine with instructions $`1, \dots, h`$ and counters $`A`$ and $`B`$ starting at 0. Instruction $`h`$ is HALT. Every other instruction is either INC($`r`$, $`j`$), which adds 1 to counter $`r`$ and goes to $`j`$, or JZDEC($`r`$, $`j`$, $`k`$), which goes to $`j`$ if $`r`$ is 0 and otherwise subtracts 1 and goes to $`k`$. Using `zero` from [V.B](#vb-arithmetic-helpers), let

```math
\mathit{is}_i = \mathrm{zero}\big((q(t - 1_t) - i)_t\big), \qquad z_r = \mathrm{zero}\big(r(t - 1_t)_t\big).
```

```isn
q() {
    [⇒] : 1,
    [1ₜ ⇒] : Q,
}

a() {
    [⇒] : 0,
    [1ₜ ⇒] : a(t - 1ₜ) + ΔA,
}

b() {
    [⇒] : 0,
    [1ₜ ⇒] : b(t - 1ₜ) + ΔB,
}

gap_at_h() {
    [⇒ (h - 1)ₜ] : 0,
}

probe() {
    [⇒] : gap_at_h(q(t)ₜ),
}
```
<sub>Tested by [`viii_i_the_two_counter_streams_are_the_ones_the_demos_run`](tests/readme.rs#L622-L629)</sub>

$`Q`$ sums one term per instruction $`i`$:

| Instruction $`i`$ | Term of $`Q`$ |
| --- | --- |
| INC($`r`$, $`j`$) | $`\mathit{is}_i \cdot j`$ |
| JZDEC($`r`$, $`j`$, $`k`$) | $`\mathit{is}_i \cdot (z_r \cdot j + (1 - z_r) \cdot k)`$ |
| HALT | $`\mathit{is}_h \cdot h`$ |

$`\Delta A`$ adds $`\mathit{is}_i`$ for each INC($`A`$, ·) and subtracts $`\mathit{is}_i \cdot (1 - z_A)`$ for each JZDEC($`A`$, ·, ·). $`\Delta B`$ does the same for $`B`$.

<details>
<summary>Proof</summary>

By induction on whole $`m`$, $`q(m)`$, $`a(m)`$ and $`b(m)`$ are the machine's instruction and counters after $`m`$ steps.

**Base.** `[1ₜ ⇒]` does not cover 0, so $`q(0) = 1`$ and $`a(0) = b(0) = 0`$.

**Step.** For $`m \ge 1`$, $`q(m - 1)`$ is a whole number in $`1, \dots, h`$, so exactly one $`\mathit{is}_i`$ reads 1 and every other reads 0. $`z_r`$ reads 1 exactly when counter $`r`$ is 0. So $`Q`$ is the next instruction, $`\Delta A`$ and $`\Delta B`$ are the counters' changes, and HALT holds $`q`$ at $`h`$.

At a coordinate $`t`$ that is not whole, each read steps back by 1 until it lands in $`[0, 1)`$, where the bases answer. So $`q(t) = q(\lfloor t \rfloor)`$. Every read at a finite coordinate finishes, by [VIII.G](#viiig-termination) with $`\delta = 1`$.

`gap_at_h` has a value only at coordinates up to $`h - 1`$. So `probe` has no value at $`t`$ exactly when $`q(t) = h`$, that is, when the machine has halted within $`\lfloor t \rfloor`$ steps. Asking whether `probe` ever reads *no value* is asking whether the machine halts. For two-counter machines that question is undecidable (Minsky, 1967). ∎

</details>

**Lean.** [TwoCounters.lean](proofs/IsnProofs/TwoCounters.lean): `simulation`, `probe_noval_iff` and `probe_ever_noval_iff`, at finite coordinates, for these streams written as Lean terms rather than parsed. Minsky's theorem is cited, not mechanised.

The same move states open problems. A stream that steps the Collatz map from $`n`$ and reads *no value* on reaching 1 does so for every $`n`$ exactly when the Collatz conjecture holds. This is why *ever / never* in [VII.F](#viif-queries) has a third answer, *unproven*.

**Run.** [two_counters_halts.isn](examples/two_counters_halts.isn) writes this construction for a machine that sets $`A`$ to 3, moves it into $`B`$ one unit at a time and halts after 10 steps. `q`, `a` and `b` match a direct simulation, and `probe` reads 0 before step 10 and *no value* from step 10 on. [two_counters_runs.isn](examples/two_counters_runs.isn) is a machine that never halts. It matches the simulation for 100 steps, and a search for its halting step, written in ISN, ends *unfinished* when the budget runs out, never with a wrong answer. [collatz.isn](examples/collatz.isn) is the Collatz stream. Every start from 1 to 1000 reaches 1 in the number of steps a direct computation gives; the longest, from 871, takes 178. Beyond 1000 the answer is *unproven*. For now the test says so, because the *ever / never* query is not built.
<sub>Tested by [`two_counters_halting_machine`](tests/demos.rs#L135-L156) · [`two_counters_machine_that_runs`](tests/demos.rs#L168-L198) · [`collatz_every_start_up_to_the_horizon_reaches_one`](tests/demos.rs#L228-L274)</sub>

### VIII.J. Static checks are exact

**Claim.** Suppose that, after clipping, a stream's scope endpoints are either all constants, or all the same anchor plus constants; $`\pm\infty`$ may appear in either case. Then never-wins, gaps and overlaps are decided exactly for every finite anchor at once, in $`O(n \log n)`$ time per key.

<details>
<summary>Proof</summary>

**The order does not depend on the anchor.** If every endpoint is constant, nothing moves. Otherwise, moving the anchor shifts every finite endpoint by the same amount and leaves $`\pm\infty`$ fixed. Either way, the order of the endpoints, and which entries cover which part of the axis, is the same for every finite anchor. Sort the endpoints once, in $`O(n \log n)`$.

**The sweep.** The distinct endpoints cut the axis into at most $`4n + 1`$ pieces: each endpoint, and each open stretch between neighbours. On each piece, the set of covering entries is constant. Sweep from left to right, keeping the active entries in a max-heap by index. Each entry is pushed and popped once, in $`O(n \log n)`$ in total, and the top of the heap is the winner on each piece.

**The checks.**
- An entry **never wins** if it is never the top on a piece it covers.
- A **gap** is an empty piece between covered ones.
- A **missing sink** is a last covered piece that stops short of $`+\infty`$.
- An **overlap** is a piece covered more than once.

**Clipping.** Clipping by a parent takes the larger start and the smaller end, which keeps every endpoint in the same form. So the sweep also runs on each $`F_k`$.

When endpoints use different anchors or free names, their order depends on the inputs. The checker then reports conditions on those inputs, as in [IV](#iv-free-names-and-units), instead of a verdict. ∎

</details>

**Lean.** [StaticChecks.lean](proofs/IsnProofs/StaticChecks.lean): `checks_anchor` (never-wins, gaps, missing sinks and overlaps agree for every two finite anchors), `EScope.eval_inter` (clipping) and `pieces` (at most $`4n + 1`$ pieces, the winner constant on each). The sort, the sweep and the $`O(n \log n)`$ bound are not mechanised.

<sub>[← VII. The language](#vii-the-language) · [↑ contents](#contents) · [IX. Related work →](#ix-related-work)</sub>

## IX. Related work

ISN was conceived without reference to existing formalisms. Each neighbour below was found afterwards, and each does its own job better than ISN does:

| Neighbour | Shares with ISN | Where ISN differs |
| --- | --- | --- |
| The CSS cascade | later declarations win, property by property | the cascade runs over scopes on an axis, and every value keeps its source |
| Hybrid automata (Henzinger, 1996) | continuous flows and discrete jumps in one model | pieces are overlapping scopes settled by order, not guarded transitions between modes |
| Fran (Elliott and Hudak, 1997) | values as functions of time | an event is a point scope, not a combinator |
| Lustre, Esterel and SCADE | streams with explicit delays; certified code generation | a delay is a shifted anchor, and the axis is dense, not a clock |
| Vélus (Bourke et al., 2017) | a Lustre compiler verified in Coq | ISN's proofs are about the specification, checked in Lean; the reader is not verified ([VIII](#viii-formal-proofs)) |
| Lola (D'Angelo et al., 2005) and RTLola | stream specifications used as runtime monitors | a monitor is an ordinary stream, with provenance ([V.H](#vh-requirement-monitors)) |
| Signal Temporal Logic (Maler and Nickovic, 2004) | properties of signals over dense time | ISN describes behaviour; a property is a stream that reads 1 where it breaks |
| NASA's FRET | structured requirements translated to temporal logic | the requirement and the model are one text |
| DMN decision tables (Calvanese et al., 2016) | gap and overlap checks over rule tables | the same checks over scopes on an axis ([VIII.J](#viiij-static-checks-are-exact)) |
| Sketch-n-Sketch (Chugh et al., 2016) | editing the output edits the program | planned for VISN ([XI.B](#xib-visn)) |
| Hazel (Omar et al., 2019) | incomplete programs still have meaning | free names play the part of holes ([IV](#iv-free-names-and-units)) |
| Bret Victor, *Inventing on Principle* (2012) | every change seen immediately | the aim of the workbench ([XI.C](#xic-the-workbench)) |

ISN wins no single row. What it attempts is the combination: one text that is read as a requirement, run as a model, drawn as a plot and checked as a monitor, under one rule of precedence.

<sub>[← VIII. Formal proofs](#viii-formal-proofs) · [↑ contents](#contents) · [X. Known limitations →](#x-known-limitations)</sub>

## X. Known limitations

* **Rate laws are approximate unless solved.** Nesting carries state between scopes exactly, but the motion inside each scope comes from its formula. A law with no known closed form is approximated piece by piece, and someone has to choose the width of the pieces.
* **Accumulation needs a rest scope.** Zeno behaviour never finishes without one ([VIII.G](#viiig-termination)). The core will not iterate, solve or cap recursion on its own.
* **Same-instant feedback is rejected.** Algebraic loops are errors. Solving them belongs in a library.
* **Look-back can be expensive.** A read at *t* may walk back to its base. The memo shares that work across reads, but one cold read of `total` at 10⁶ makes about 10⁶ reads. Only the flight profile bounds it ([VII.H](#viih-profiles)).
* **Conflicting requirements are settled silently.** Overlapping scopes are settled by order. That is the point of ISN, but when two requirements disagree, it hides the disagreement. The requirements profile makes it an error.
* **One behaviour, not a set.** A stream describes one behaviour for each binding of its inputs. Nondeterminism, and reasoning over every possible behaviour, as reachability analysis does for hybrid automata, go only as far as free names reach.
* **One axis.** Several progressions are written as streams with value inputs, such as a family `star(k)` read over a list's coordinates ([V.F](#vf-lists-and-families)). There is no second subscript.
* **Some questions have no general answer.** Whether a stream ever reaches a gap is undecidable ([VIII.I](#viiii-two-counters)). The planned *ever / never* query checks up to a horizon and says so.
* **Units are only symbols.** They multiply, cancel and convert, but there are no dimension types, and `m` for metre collides with `m` for mass.
* **Readability is unmeasured.** The motivation is that placement is easier to read than conditional logic. That has not been tested, nor has the scale at which dense, industrial descriptions bring the friction back.
* **Errors only, so far.** The reader, `isn check` and `isn json` are built, and the readings in this document that a test reads are linked to it. Warnings, hints, info and the queries are specified, not built, so the parts that describe them are specification only ([XI](#xi-ecosystem-and-roadmap)).

<sub>[← IX. Related work](#ix-related-work) · [↑ contents](#contents) · [XI. Ecosystem and roadmap →](#xi-ecosystem-and-roadmap)</sub>

## XI. Ecosystem and roadmap

ISN is the base of four repositories and a site. Each depends only on the ones before it:

```mermaid
flowchart LR
    isn["umayl/isn<br/>specification and reader"] --> visn["umayl/visn<br/>views"]
    isn --> wb["umayl/isn-workbench<br/>editor and inspector"]
    visn --> wb
    isn --> vs["umayl/vscode-isn<br/>editor support"]
```

| Project | Holds | Builds on | State |
| --- | --- | --- | --- |
| `umayl/isn`, this one | the specification, [grammar](isn.ebnf), reference implementation in Rust, and proofs | nothing | **built:** parser, desugarer, reader, `isn check` and `isn json`<br>**planned:** warnings, hints and info; the queries of [VII.F](#viif-queries) |
| `umayl/visn` | views written in ISN's own syntax | `isn` | **built:** the vocabulary of keys and marks, `visn scene` and the scene format, tested on every example in its documentation<br>**planned:** edits on the drawing that flow back to the text, the built-in views Lanes and Orbit, and drags that write back through known inverses |
| `umayl/isn-workbench` | an editor and inspector: Flutter over the Rust core | `isn`, `visn` | planned |
| `umayl/vscode-isn` | the Visual Studio Code extension: highlighting first, then a language server | `isn` | **built:** the TextMate grammar and highlighting, tested on every program in this document<br>**planned:** semantic tokens and hovers from the core, then `isn lsp` over the same boundary as `isn json` |
| isn-lang.org (in progress) | the site, drafted in `umayl/isn-website`, with the workbench's web build planned at `isn-lang.org/workbench` and VISN at `isn-lang.org/visn` | `isn` | in progress |

The [roadmap](ROADMAP.md) lists every task, the test that closes it and what is done. An item is checked only when it is implemented and a test reproduces it.

### XI.A. The toolchain

The reference implementation is a Rust library and a command-line tool with two commands. Run alone, the tool says so:

```text
usage: isn check FILE
       isn json < REQUEST
       isn --help | --version
```
<sub>Tested by [`xi_a_the_toolchain`](tests/readme.rs#L632-L663)</sub>

| Command | Does | Exits with |
| --- | --- | --- |
| `isn check FILE` | prints every error found before a read, in the format of [VII.G](#viig-diagnostics) | 0 with none, 1 with some, 2 if the file cannot be read |
| `isn json < REQUEST` | answers one JSON request on standard input with one JSON response on standard output | 0 whenever it answers, even with errors; 2 if the request cannot be read |
| `isn --help`, `isn --version` | prints the usage above, or the version | 0 |

A request holds a program, a value to read and a coordinate to read it at. Here is `signal` from [II.B](#iib-streams-and-scopes), read at 3:

```json
{"source": "signal() {\n    [⇒] : 0,\n    [0ₜ ⇒ 5ₜ] : 1,\n    [3ₜ] : 2,\n}\n", "query": "signal", "at": "3"}
```
<sub>Tested by [`xi_a_the_toolchain`](tests/readme.rs#L632-L663)</sub>

```json
{
  "isn_json": 0,
  "diagnostics": [],
  "reading": {
    "kind": "value",
    "value": {"type": "number", "key": "2", "display": "2", "exact": true, "float": 2.0},
    "from": {"in": "source", "start": 55, "end": 65, "line": 4, "col": 5, "end_line": 4, "end_col": 13}
  },
  "display": "2"
}
```
<sub>Tested by [`xi_a_the_toolchain`](tests/readme.rs#L632-L663)</sub>

The reading is 2, and `from` is its provenance: line 4, the point `[3ₜ] : 2`. A host draws, checks or links back to the source from this alone. [docs/json.md](docs/json.md) specifies every field, every kind of reading and value, the optional `budget` and `outline`, and the Rust API beneath the JSON. Today `diagnostics` holds errors only ([VII.G](#viig-diagnostics)).

### XI.B. VISN

A view is an ISN stream whose keys are visual. VISN adds a vocabulary, not syntax:

```isn
mint: { r: 0.6, g: 1, b: 0.8 }
red: { r: 1, g: 0, b: 0 }

ball_view(xₜ) {
    [⇒] : {
        mark: dot,
        y: height(t),
        fill: mint,
    },
    [xₜ + 2ₜ] : {
        fill: red,
    },
}
```
<sub>Tested by [`xi_b_visn`](tests/readme.rs#L666-L673)</sub>

| at | `ball_view(0ₜ)` |
| --- | --- |
| 1 | `{ mark: dot, y: height(1), fill: { r: 0.6, g: 1, b: 0.8 } }` |
| 2 | `{ mark: dot, y: height(2), fill: { r: 1, g: 0, b: 0 } }` |
| 3 | `{ mark: dot, y: height(3), fill: { r: 0.6, g: 1, b: 0.8 } }` |

The dot turns red for the one instant of impact. Per-key precedence keeps its position and its shape: the point overrides `fill` and nothing else. Until a model binds `height`, it stays a free name, and the view still reads. `mint` and `red` are ordinary bindings, because VISN knows no colour names: a fill is a block `{ r, g, b }` in sRGB, each channel from 0 to 1, and a fade is a path inside each channel. The keys are `mark` (`dot`, `line` or `text`), `x`, `y`, `z`, `x2`, `y2`, `z2`, `size`, `fill` and `text`. A view is read, traced and checked by the same rules as any stream, so a mark that never appears is a declaration that never wins.

`visn scene`, in [umayl/visn](https://github.com/umayl/visn), reads a view at a coordinate and writes a scene: the marks, each key's number, colour or text, and the line that won it. A renderer draws the scene without knowing ISN. A key the view leaves out, like `x` and `size` here, is recorded as absent and never invented: the ball uses one dimension, and the theme sizes the dot. [docs/scene.md](https://github.com/umayl/visn/blob/main/docs/scene.md) specifies the format, and its tests send every example in it again.

### XI.C. The workbench

The workbench is planned. It is where the queries in [VII.F](#viif-queries) become things to touch: a minimal, dark surface on which you scrub along the axis and watch readings change. Clicking a value shows the line that won it, and the trail behind that line. Dragging a drawn mark edits the text that placed it. Every choice made in a session stays in a trail that can be walked back. The workbench adds no meaning: everything it shows is a query over the same winners.

| Panel | Shows | Asks |
| --- | --- | --- |
| editor | the ASCII source in its Unicode display, with diagnostics and quick fixes | `isn json`, as it is today |
| timeline | scopes as bars, gaps hatched, and a scrubber for *t* | coverage |
| inspector | the winning line for every key, linked to its source | read, then upflow |
| free inputs | the free names, bound by sliders or values | read, with the names bound |
| canvas | the VISN view at the scrubbed coordinate | read |

### XI.D. Editor support

Editor support lives in `umayl/vscode-isn`. Its TextMate grammar is built: it highlights both spellings, and its tests run it over every program in this document. The isn-lang.org highlighter will use the same grammar, and so can GitHub once `.isn` files are common enough. A grammar sees only tokens, so it cannot tell a free name from an input where they are used, or report an error. The rest comes next. Semantic tokens and hovers go into the core's JSON boundary, which the workbench's editor uses too, and `isn lsp` only translates the Language Server Protocol to that boundary. Every squiggle and hover comes from the Rust core, so an editor shows exactly what `isn check` prints and never runs a second idea of the language.

### XI.E. Benchmarks

The reader is built but has not been measured. Benchmarks will be added here once it has, and not before. Planned measurements:

- read throughput, cold and memoised;
- check time against the number of entries, to confirm $`O(n \log n)`$;
- the cost of exact rationals against floating point;
- the same descriptions written in established tools.

Until those numbers exist, this document makes no claim about speed.

### XI.F. Proofs in Lean

[VIII](#viii-formal-proofs) is mechanised in Lean 4 and Mathlib, in [proofs/](proofs/), one file per section. `lake build` checks every proof, and [Check.lean](proofs/Check.lean) prints the axioms of the main statements: only `propext`, `Classical.choice` and `Quot.sound`. The proofs are about the model of [VIII.A](#viiia-definitions), not about the Rust reader. [proofs/README.md](proofs/README.md) lists what each section leaves out.

<sub>[← X. Known limitations](#x-known-limitations) · [↑ contents](#contents) · [Glossary →](#glossary)</sub>

## Glossary

Each term links here from its first use in the text. The last column is where the term is defined in full.

| Term | Meaning | Defined in |
| --- | --- | --- |
| <a id="g-axis"></a>**axis** | The one line every value lives on, written *t*. Usually time, but any progression will do. | [II.A](#iia-one-axis) |
| <a id="g-coordinate"></a>**coordinate** | A position on the axis, tagged with ₜ: `2ₜ` is a coordinate, `2` is a number. Inside a value, a bare `t` is the coordinate being read. | [II.A](#iia-one-axis) |
| <a id="g-stream"></a>**stream** | A name, optional inputs and a body of entries. It holds no state, and produces a value only when it is read. | [II.B](#iib-streams-and-scopes) |
| <a id="g-entry"></a>**entry** | One line of a body: a scope, a colon and a value, such as `[0ₜ ⇒ 5ₜ] : 1`. | [II.B](#iib-streams-and-scopes) |
| <a id="g-scope"></a>**scope** | Where an entry applies: a span or a point. | [II.B](#iib-streams-and-scopes) |
| <a id="g-span"></a>**span** | `[a ⇒ b]`: every coordinate from *a* to *b*, both ends included. A missing end runs to the parent's. | [II.B](#iib-streams-and-scopes) |
| <a id="g-point"></a>**point** | `[a]`: one coordinate. An event is a point that wins its instant. | [II.B](#iib-streams-and-scopes) |
| <a id="g-fallback"></a>**fallback** | A broad scope written first, so that later scopes override it wherever they apply. | [II.B.2](#iib2-every-value-has-a-scope) |
| <a id="g-shorthand"></a>**shorthand** | A short form that means exactly one long form, such as `name: value`. | [II.B.3](#iib3-the-name-value-shorthand), [VI](#vi-shorthands) |
| <a id="g-block"></a>**block** | A value with keys, `{ velocity: falling }`. Precedence between blocks is settled key by key. | [II.C](#iic-later-wins-per-key) |
| <a id="g-winner"></a>**winner** | The entry that decides a reading: the last one in the text whose scope covers the coordinate. | [II.C](#iic-later-wins-per-key) |
| <a id="g-reading"></a>**reading** | What a stream gives at a coordinate: a value, no value, `undefined`, unknown coverage, an error, or unfinished. | [VII.D](#viid-how-a-reading-is-computed) |
| <a id="g-provenance"></a>**provenance** | The line that supplied a value. Every reading carries it. | [VII.D](#viid-how-a-reading-is-computed) |
| <a id="g-gap"></a>**gap** | A stretch that no scope covers. A read there has no value, which is never zero. | [II.D](#iid-gaps-undefined-and-the-terminal-sink) |
| <a id="g-undefined"></a>**undefined** | A declared absence: the author says that a value is unknown. Unlike a gap, it can be caught. | [II.D](#iid-gaps-undefined-and-the-terminal-sink) |
| <a id="g-catcher"></a>**catcher** | The scope `[undefinedₜ]`, which catches a read at an undefined coordinate. | [II.D](#iid-gaps-undefined-and-the-terminal-sink) |
| <a id="g-terminal-sink"></a>**terminal sink** | A span with no end, `[a ⇒]`, so that the stream stays defined after its last change. | [II.D](#iid-gaps-undefined-and-the-terminal-sink) |
| <a id="g-input"></a>**input** | A name in a stream's parentheses: a coordinate input `xₜ` or a value input `v`. | [III.A](#iiia-inputs) |
| <a id="g-anchor"></a>**anchor** | A coordinate input, such as `xₜ`: where this copy of the stream begins. Shifting it reads behind or ahead. | [III.A](#iiia-inputs) |
| <a id="g-free-name"></a>**free name** | A name defined nowhere, such as `falling`. A reading keeps it as a symbol until something binds it. | [IV](#iv-free-names-and-units) |
| <a id="g-list"></a>**list** | A stream of points over an index. There are no variadic arguments. | [II.B.4](#iib4-lists) |
| <a id="g-base"></a>**base** | An entry that ends a chain of reads: it answers without reading the stream again. | [III.D.2](#iiid2-missing-bases) |
| <a id="g-unfinished"></a>**unfinished** | The reading of a chain of reads that outran its step budget. Not a value, and not an error. | [III.D.4](#iiid4-chains-that-run-forever) |
| <a id="g-budget"></a>**budget** | The number of read steps the host allows one reading. The core never sets it. | [VII.E](#viie-architecture) |
| <a id="g-desugaring"></a>**desugaring** | Rewriting each shorthand into the core forms: scopes and values only. | [VII.C](#viic-desugaring) |
| <a id="g-query"></a>**query** | A question asked of the winners: a reading, a trace, a gap check. | [VII.F](#viif-queries) |
| <a id="g-diagnostic"></a>**diagnostic** | An error, warning, hint or note about a line of source. | [VII.G](#viig-diagnostics) |
| <a id="g-profile"></a>**profile** | A named set of extra rules for one use, such as flight software. | [VII.H](#viih-profiles) |

<sub>[← XI. Ecosystem and roadmap](#xi-ecosystem-and-roadmap) · [↑ contents](#contents) · [Chronology →](#chronology)</sub>

## Chronology

**02 September 2026.** The first draft ([e9ca1e9](https://github.com/umayl/isn/commit/e9ca1e9), committed the next day, with fixes in [691b22c](https://github.com/umayl/isn/commit/691b22c) and [682c2d3](https://github.com/umayl/isn/commit/682c2d3)). It introduced:

- the *t* axis;
- braces as containers;
- the arrow, with and without bounds;
- passive streams;
- precedence in the manner of CSS;
- deliberate gaps;
- nesting clipped by its parent;
- the terminal sink.

It closed by asking for three things: a formal grammar, numerical rules for feedback, and testing of cognitive load.

**05 October 2026.** Streams as axes ([4f6a722](https://github.com/umayl/isn/commit/4f6a722)). Tagging a stream's output, `stream(xₜ)ₜ`, lets one stream be read at another's value, so a stream's scopes can describe a region. The feedback limitation was reworded toward numerical rules and solvers in the compiler's back end.

**24 December 2026.** The restructure ([26f3591](https://github.com/umayl/isn/commit/26f3591)).

- The impact in the ball example moved last: in the draft it never won ([I](#i-a-first-stream)).
- Precedence is settled per key, and a same-coordinate read sees only the entries above it ([II.C](#iic-later-wins-per-key)).
- `undefined` became a declaration, with `[undefinedₜ]` to catch it ([II.D](#iid-gaps-undefined-and-the-terminal-sink)).
- Reading behind and ahead, with the direction rule ([III.B](#iiib-reading-behind-and-ahead)).
- Free names and units ([IV](#iv-free-names-and-units)).
- Patterns ([V](#v-patterns)).
- Shorthands, with their conditions ([VI](#vi-shorthands)).
- The split between notation and language, the [grammar](isn.ebnf), the reading algorithm, queries, diagnostics and profiles ([VII](#vii-the-language)).
- Paper proofs ([VIII](#viii-formal-proofs)).

Of the first draft's three requests, the grammar and the feedback rules now exist on paper. Cognitive load is still untested.

**24–25 December 2026.** The reference implementation. The lexer, parser, desugarer and reader came first ([5c6150b](https://github.com/umayl/isn/commit/5c6150b)), then `isn check` and the JSON boundary `isn json` ([4fb1854](https://github.com/umayl/isn/commit/4fb1854), [XI.A](#xia-the-toolchain)). The grammar now exists as a parser too. A program in this document that a test reads links to that test, and warnings, hints, info and the queries are marked as planned wherever they appear.

<sub>[← Glossary](#glossary) · [↑ contents](#contents) · [Conclusion →](#conclusion)</sub>

## Conclusion

Conventional notation often spends the reader's attention on syntax instead of structure. ISN makes the opposite bet: two facts, where a value holds and which declaration wins, are enough to describe change, continuous or discrete, without conditional gates. It treats logic not as a series of gates, but as structural geography along a universal axis of progression.

A falling ball, a recurrence, a traffic cycle, a running total, a state machine and a comparison are each one stream, written by placement and order alone. Because every reading is a choice of winner, the same text answers where its values come from, where it is wrong, and what it looks like.

Whether that holds at industrial scale, and whether people really read it faster, are the questions the implementation and the workbench exist to answer.

<sub>[← Chronology](#chronology) · [↑ contents](#contents) · [Acknowledgements →](#acknowledgements)</sub>

## Acknowledgements

The interval-scoped notation, its container syntax and its priority rules were conceived independently, from first principles, as a response to the visual overhead, hidden discontinuities and structural ambiguities of traditional calculus pedagogy. The related systems in [IX](#ix-related-work) were consulted afterwards, to place the design and to borrow test cases. The Mars Polar Lander account in [VII.F](#viif-queries) follows NASA's public lesson learned. The requirements and formulas behind [fret_fsm.isn](examples/fret_fsm.isn) come from the finite-state-machine case study of NASA's [FRET](https://github.com/NASA-SW-VnV/fret) (Apache-2.0), quoted with attribution; no FRET files are included.

<sub>[← Conclusion](#conclusion) · [↑ contents](#contents)</sub>
