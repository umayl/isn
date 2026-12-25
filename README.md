**Author:** Oladapo Oyelaja  
**Date:** 24 December 2026

# ISN

> *"By relieving the brain of all unnecessary work, a good notation sets it free to concentrate on more advanced problems, and in effect increases the mental power of the race."* — Alfred North Whitehead, *An Introduction to Mathematics* (1911)

I have been programming since I was eight or nine, and over the years I have become accustomed to judging a solution not only by whether it works, but by the means through which it does. That habit followed me into an AP Calculus BC class, where I found myself trying to rationalize the assignments placed in front of me. The reasoning behind the methods seemed sound; the way they were conveyed did not. "That works, but there's surely a better way to convey this," I thought to myself, repeatedly.

Mathematical notation and programming languages are the same ontological pursuit: both are attempts to abstract the world around us. Stripped of their instruments, both perform the same operation—distilling the irreducible complexity of reality into coherent, deterministic structure. Why, then, do two fields confronting the same problem—continuity, or rather, continuous change—arrive at such different solutions? Mathematics reaches for ever more sophisticated abstraction, extending algebra with limits, calculus and analysis to describe what algebra alone cannot capture. Computer science faces the inverse problem, approximating a continuous world inside discrete machinery. One builds abstractions that reason about continuity; the other approximates continuity with discrete representations.

Perhaps the divergence is a consequence of the notations themselves. If both fields face the same tension between continuous phenomena and discrete representation, there may be a lower-level notation from which both approaches can be derived. Strip change down to two questions—*where does a value hold, and which declaration wins?*—and the paradox loosens. A continuous span and a discrete instant become one construct, written with or without an arrow. An event is simply a later declaration that wins its instant. A piecewise function, a state machine and a running total become the same object: values placed along an axis.

What follows is that notation: **ISN** (Interval-Scoped Notation), a declarative notation for hybrid continuous-discrete streams, and a strict language derived from it.

- **Placement.** A value lives in a scope on one axis, *t*: a span `[a ⇒ b]` or a point `[a]`. Outside every scope a stream has no value, and the gap is visible on the page.
- **Precedence.** Where scopes overlap, the later one wins, separately for each key, as declarations do in the CSS cascade. There is no `if`: a comparison is a scope read at a value.
- **Provenance.** Every reading is decided by which declaration won, so every value can name the line that supplied it.
- **One object, many questions.** Reading a value, finding a mistake, tracing a dependency and drawing a picture are all questions about the same winners. None of them is a feature bolted on beside the language.

**Status.** Nothing here runs yet. This document is the specification. A reference implementation in Rust is being built in this repository, and the [roadmap](ROADMAP.md) separates what is specified from what is implemented and tested. Every reading below was worked by hand or in a throwaway harness; each will become a test when the core lands. Two companion projects will build on it: **VISN**, views written in ISN's own syntax, and a **workbench** for editing, scrubbing and inspecting both ([XI](#xi-ecosystem-and-roadmap)).

### How to read this

| You want | Read |
| --- | --- |
| the idea, in one example | [I](#i-a-first-stream) |
| to write the notation | [II](#ii-primitives) to [VI](#vi-shorthands) |
| to implement the language | [VII](#vii-the-language) and [isn.ebnf](isn.ebnf) |
| to know why the rules hold | [VIII](#viii-formal-proofs) |
| to see how the design got here | [Chronology](#chronology) |

Sections I to VI are the **notation**: Unicode, as it is written by hand and as the tools display it. Section VII is the **language**: the same text in strict ASCII, with a grammar, and what a machine does with it. Section VIII proves the rules the rest of the document leans on. Each claim is stated in full; its proof is folded beneath it, one click away.

## Contents

**The notation**

- [I. A first stream](#i-a-first-stream)
- [II. Primitives](#ii-primitives): [one axis](#iia-one-axis) · [streams and scopes](#iib-streams-and-scopes) · [later wins](#iic-later-wins-per-key) · [gaps and `undefined`](#iid-gaps-undefined-and-the-terminal-sink) · [nesting](#iie-nesting) · [values](#iif-values)
- [III. Calls, anchors and feedback](#iii-calls-anchors-and-feedback): [inputs](#iiia-inputs) · [reading behind and ahead](#iiib-reading-behind-and-ahead) · [cycles and totals](#iiic-cycles-and-running-totals) · [what never finishes](#iiid-what-never-finishes)
- [IV. Free names and units](#iv-free-names-and-units)
- [V. Patterns](#v-patterns): [comparisons](#va-comparisons-instead-of-if) · [arithmetic](#vb-arithmetic-helpers) · [logic](#vc-logic-as-arithmetic) · [events](#vd-events) · [totals and windows](#ve-running-totals-and-windows) · [lists and families](#vf-lists-and-families) · [state machines](#vg-state-machines) · [monitors](#vh-requirement-monitors)
- [VI. Shorthands](#vi-shorthands)

**The language**

- [VII. The language](#vii-the-language): [notation to language](#viia-from-notation-to-language) · [grammar](#viib-grammar) · [desugaring](#viic-desugaring) · [reading](#viid-how-a-reading-is-computed) · [architecture](#viie-architecture) · [queries](#viif-queries) · [diagnostics](#viig-diagnostics) · [profiles](#viih-profiles)
- [VIII. Formal proofs](#viii-formal-proofs): [definitions](#viiia-definitions) · [one winner](#viiib-one-winner) · [swaps](#viiic-swapping-neighbours) · [containment](#viiid-containment) · [layers](#viiie-layers) · [hints](#viiif-hints-preserve-readings) · [termination](#viiig-termination) · [comparisons](#viiih-comparisons-are-exact) · [two counters](#viiii-two-counters) · [static checks](#viiij-static-checks-are-exact)

**Context**

- [IX. Related work](#ix-related-work) · [X. Known limitations](#x-known-limitations) · [XI. Ecosystem and roadmap](#xi-ecosystem-and-roadmap) · [Chronology](#chronology) · [Conclusion](#conclusion) · [Acknowledgements](#acknowledgements)

## I. A first stream

A ball falls for two units of *t*, strikes the ground, and moves on:

```text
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

Read from `x = 0`, as `ball(0ₜ)`:

| *t* | Reading | Supplied by |
| --- | --- | --- |
| −1 | no value | nothing: no scope covers −1 |
| 0, 1, 1.99 | `{ velocity: falling }` | line 3 |
| 2 | `{ velocity: stopped, mass: empty }` | `velocity` by line 10, `mass` by line 7 |
| 2.01, 3, 100 | `{ velocity: speed, mass: empty }` | lines 6 and 7 |

The same stream, laid along the axis. Each bar is where a line applies; where bars overlap, the one written later wins:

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

* **One construct for both kinds of change.** `[xₜ ⇒ xₜ + 2ₜ]` is a continuous span. `[xₜ + 2ₜ]` drops the arrow and becomes a single instant: the impact.
* **Later wins, key by key.** Three scopes meet at t = 2. The impact is written last, so it wins `velocity`. It says nothing about `mass`, so `mass` still comes from line 7.
* **A terminal sink.** `[xₜ + 2ₜ ⇒]` omits its end, so it runs to ∞ₜ. After its last change, the ball stays defined.
* **Abstract states.** `falling`, `speed`, `stopped` and `empty` are defined nowhere. They are free names ([IV](#iv-free-names-and-units)): readings keep them as symbols until something binds them.

An earlier draft of this document wrote the impact second. The span written after it then won at t = 2, and the impact never showed. The tools report exactly this case as a warning: a declaration that never wins ([VII.G](#viig-diagnostics)).

<sub>[↑ contents](#contents)</sub>

## II. Primitives

### II.A. One axis

The subscript *t* marks the axis of progression. It is most naturally read as time, but nothing makes it temporal: it can be distance, temperature, an index or any other trajectory. A subscript states which axis the value on its left lives on: `2ₜ` is a coordinate, `2` is a number. Tagging twice changes nothing, `(fₜ)ₜ = fₜ`, and the tools flag the second tag.

There is one axis. Every other progression is either an input, like `v` in `velocity(xₜ, v)`, or a stream whose output becomes another stream's coordinate ([V.A](#va-comparisons-instead-of-if)). Inside a value, a bare `t` is the coordinate being read.

### II.B. Streams and scopes

A stream is a name, optional inputs and a body of entries. Each entry is a scope, a colon and a value:

```text
signal() {
    [⇒] : 0,
    [0ₜ ⇒ 5ₜ] : 1,
    [3ₜ] : 2,
}
```

`signal` reads 0 before 0, 1 from 0 to 5, 2 at exactly 3, and 0 again after 5.

| Scope | Covers |
| --- | --- |
| `[a ⇒ b]` | every coordinate from *a* to *b*, both ends included |
| `[a]` | the single coordinate *a* |
| `[a ⇒]` | *a* onward; the missing end is ∞ₜ, clipped by the parent |
| `[⇒ b]` | up to *b*; the missing start is −∞ₜ, clipped by the parent |
| `[⇒]` | the whole parent span |

* **Streams are passive.** A stream holds no state and pushes nothing. It produces a value only when it is read at a coordinate.
* **No scopeless values.** Even a constant has a scope: `[⇒] : 3`. A fallback is a broad scope written first; later scopes override it where they apply, as `[⇒] : 0` does above.
* **Shorthand.** `name: value` means `name() { [⇒] : value }`, a constant over the whole enclosing span. Inside a block it reads like a CSS declaration: `{ velocity: stopped }`. [VI](#vi-shorthands) lists every shorthand and the condition under which it means the same thing.
* **Lists.** A list is a stream of points over an index. There are no variadic arguments.

```text
xs() {
    [0ₜ] : 3,
    [1ₜ] : 1,
    [2ₜ] : 4,
    [3ₜ] : 1,
    [4ₜ] : 5,
}
```

### II.C. Later wins, per key

Within a stream, each entry supersedes the entries before it wherever they overlap. When both values are blocks, precedence is settled separately for each key, as the CSS cascade settles each property; in every other case the later value replaces the earlier one.

```text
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

| *t* | Per key (ISN) | Whole block (rejected) |
| --- | --- | --- |
| 0.5 | `{ velocity: falling, mass: full }` | `{ velocity: falling, mass: full }` |
| 1.5 | `{ velocity: speed, mass: full }` | `{ velocity: speed }` |
| 3 | `{ velocity: speed }` | `{ velocity: speed }` |

Replacing whole blocks would erase `mass` the moment `velocity` changed, and the ball in [I](#i-a-first-stream) would lose its mass at the instant of impact.

**Top-down at the same coordinate.** A stream may read itself at the coordinate it is defining, but it sees only the entries above the one doing the reading:

```text
boost() {
    [⇒] : 2,
    [0ₜ ⇒ 1ₜ] : boost(t)·10,
}
```

`boost` reads 2 outside [0, 1] and 20 on it: line 3 reads `boost(t)` and sees only line 2. With nothing above, the same read has no answer: `a() { [⇒] : a(t) + 1 }` is an error ([III.D](#iiid-what-never-finishes)). Visibility is per stream, not per file. Any stream can call any other, above or below it: `drop` in [III.D](#iiid-what-never-finishes) calls `bounce`, which is defined after it.

### II.D. Gaps, `undefined` and the terminal sink

A coordinate that no scope covers has no value. Gaps are legal and deliberate: they are how a stream says *nothing here*, and they are never filled silently. Because the bounds of every scope are written on the page, a discontinuity is visible where it occurs instead of hidden in the logic.

Two warnings guard against accidents. Once a stream with a span has started, an uncovered stretch is a warning. So is a last span that stops short of ∞ₜ: the final transition should be a **terminal sink**, a scope that reaches ∞ₜ, so the stream stays defined after its last change. A stream of points alone is a list, read at its points, and neither warning applies to it.

**`undefined` is a declaration.** It claims its scope like any other value and wins or loses by order:

```text
sensor() {
    [⇒] : 20 + 2·t,
    [3ₜ ⇒ 4ₜ] : undefined,
}
```

`sensor` reads 24 at 2, `undefined` from 3 to 4, and 30 at 5. A gap and `undefined` both mean *no value*, but only `undefined` overrides: a gap cannot hide what an earlier entry declared. Writing `undefined` also tells the tools a gap is deliberate, so the gap warning stays quiet.

**`[undefinedₜ]` catches a missing coordinate.** When a stream is read at a coordinate that itself has no value, the only entry that can answer is `[undefinedₜ]`, as SQL's `IS NULL` is the only test that catches a null. `[⇒]` covers every number but never catches `undefined`, so a fallback cannot hide a failed input:

```text
yaw() {
    [⇒] : 0,
    [20ₜ ⇒ 60ₜ] : 3·(t - 20),
    [undefinedₜ] : hold,
}
```

`yaw(sensor(t)ₜ)` reads 12 at 2, `hold` at 3.5 and 30 at 5. Without line 4 it would read `undefined` at 3.5, naming `sensor` as the cause. Since no other scope can cover an undefined coordinate, line 4 means the same written first or last.

**An undefined endpoint makes coverage unknown.** If a scope's end has no value, nobody knows what the scope covers. Readings inside its possible reach are `undefined`, with the endpoint as their provenance; they never fall through to earlier entries:

```text
ramp() {
    [⇒] : 0,
    [undefinedₜ ⇒ 5ₜ] : 1,
}
```

`ramp` reads `undefined` at 3 and 0 at 6, past the known end. A comparison in the IEEE or SQL style would read 0 at 3 and hide the failure. Written literally, as here, an undefined endpoint is a warning, because every intent behind it has a precise spelling:

| Intent | Write |
| --- | --- |
| it never happens | `∞ₜ`: an event that never happens sits at infinity |
| it never ends | omit the end: `[xₜ ⇒]` |
| it is real, but not known yet | a free name: `[xₜ ⇒ endₜ]` ([IV](#iv-free-names-and-units)) |
| nothing belongs here | a gap, or `: undefined` written after what it overrides |

A computed endpoint that fails behaves the same way, without the warning. A plain `: undefined` value is ordinary and draws no warning.

### II.E. Nesting

A value can itself be a block of named streams. Children are read at the parent's coordinate and clipped by the parent's scope: a child cannot outlive or escape the span that contains it.

```text
velocity(xₜ, v) {
    [xₜ ⇒] : v,
}

late(xₜ) {
    [xₜ ⇒ xₜ + 2ₜ] : {
        velocity(xₜ + 1ₜ, falling),
    },
}
```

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

So `-x²` is `−(x²)`, and `f(x)ₜ` tags the result of the call.

* **Juxtaposition is notation only.** By hand, `2v` and `½gt²` are products, as in any textbook. The language does not accept them ([VII.A](#viia-from-notation-to-language)): in ASCII, `2*t` and `2_t` are one keystroke apart, and people read `a/2v` both ways. Parentheses after a name always mean a call, so `v(t - x)` calls `v`; the product is `v·(t - x)`.
* **Numbers are exact.** Decimal literals are exact rationals, so `0.1 + 0.2` is `0.3` and a point event at `[0.3ₜ]` is hit exactly. In binary floating point, 0.1 + 0.2 is 0.30000000000000004, and a sampler stepping by 0.1 passes that event without any error. Native functions (`exp`, `sin`, `cos`, `sqrt`) are approximate and labelled as such.
* **Infinity is a coordinate.** `x + ∞ = ∞` for finite *x*, so `xₜ + ∞ₜ` is `∞ₜ`. Expressions with no meaning, such as `−∞ + ∞` and division by zero, are errors, not special values. `0·∞` is an error for now; that choice is provisional.
* **Paths inside values.** Inside a value, `a ⇒ b` is a continuous path over the enclosing finite scope: `a + (b − a)·progress`, where `progress` runs from 0 at the scope's start to 1 at its end. `[0ₜ ⇒ 2ₜ] : 0.6 ⇒ 1.0` grows from 0.6 to 1.0. In brackets, the arrow spans the axis; in a value, it moves the value. `progress` is reserved, like `t`.

<sub>[↑ contents](#contents)</sub>

## III. Calls, anchors and feedback

### III.A. Inputs

```text
velocity(xₜ, v) {
    [xₜ ⇒] : v,
}
```

An input written with `ₜ` is an **anchor**: the coordinate at which this copy of the stream begins. Inside the stream, the anchor's bare name is that coordinate as a number, so `t - x` is the distance travelled since the start. Every other input is a value or a stream. A bare stream name passes the stream itself, so the callee can read it anywhere; in a value position, a bare stream is read at the current *t*. A stream without inputs is read at a coordinate by calling it: `xs(2ₜ)`, `total(t - 1ₜ)`.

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

```text
x(aₜ) {
    [aₜ ⇒ aₜ + 1ₜ] : 1,
    [aₜ + 1ₜ ⇒] : x(aₜ + 1ₜ)/2 + 1,
}
```

This is xₙ = xₙ₋₁/2 + 1 with x₀ = 1. `x(1ₜ)` reads 1 at 1.5, 3/2 at 2 and 2.5, and 7/4 at 3.5, approaching 2. Unchanged arguments give the earlier self; changed arguments give an evolved state, as `bounce` in [III.D](#iiid-what-never-finishes) passes `v/2` to each bounce.

Whether a self-call finishes depends on which side of the recursive scope its base lies, not on the sign of the shift:

| Base | Recursive scope | Anchor shift | Result |
| --- | --- | --- | --- |
| at the start | right of the anchor | `+` | finishes |
| at the start | right of the anchor | `-` | moves away from its base: error |
| at the end | left of the anchor | `-` | finishes |
| at the end | left of the anchor | `+` | moves away from its base: error |

A `-` shift is correct when the base lies at the end, as in countdowns, deadlines and backward induction. If no entry written after the recursive one covers part of its scope, a self-call that moves away from its base can never finish. That is an error, and its fix flips the sign ([VIII.G](#viiig-termination)). If a later entry does cover part of the scope, it may stop the chain, so the tools leave the read to the step budget instead. Every other shifted call is legal in both directions—streams are passive, so reading ahead is allowed—and the tools label it *1ₜ behind* or *1ₜ ahead*. The language never reinterprets a call: the same text means the same thing everywhere.

### III.C. Cycles and running totals

A cycle is a self-call at the end of its period:

```text
light(xₜ) {
    [xₜ ⇒ xₜ + 30ₜ] : green,
    [xₜ + 30ₜ ⇒ xₜ + 35ₜ] : yellow,
    [xₜ + 35ₜ ⇒ xₜ + 60ₜ] : red,
    [xₜ + 60ₜ ⇒] : light(xₜ + 60ₜ),
}
```

`light(0ₜ)` reads `green` at 0, `yellow` at 31, `red` at 59, `green` at 60 and `red` at 1000.

A running total needs no anchor. It shifts the coordinate instead: the base first, then a step that reads one unit earlier.

```text
total() {
    [⇒] : 0,
    [0ₜ ⇒] : total(t - 1ₜ) + xs(t),
}
```

Over the list `xs` from [II.B](#iib-streams-and-scopes), `total` reads 3, 4, 8, 9 and 14 at 0 through 4. At 5 it is an error, because `xs` has no value there: the gap is reported, not treated as zero. Between whole numbers `xs` has no value either, so `total` is read at whole numbers.

### III.D. What never finishes

* **Same-instant loops.** `a() { [⇒] : a(t) + 1 }` asks for its own value at the instant it is defining, with no entry above to answer ([II.C](#iic-later-wins-per-key)). Such a loop has zero, one or many solutions, so it is an error. Solving these loops belongs in a library, never in the core.
* **Missing bases.** `m() { [0ₜ ⇒] : m(t - 1ₜ) + 1 }` read at 0 asks for t = −1, which no scope covers. The read fails and names the gap.
* **Accumulation.** A ball dropped from 4.9, bouncing with half its speed each time:

```text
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

| *t* | Height | Phase |
| --- | --- | --- |
| 0.5 | 147/40 = 3.675 | the drop |
| 1.5 | 49/40 = 1.225 | bounce 1 |
| 2.25 | 49/160 = 0.30625 | bounce 2 |
| 2.9 | 147/32000 ≈ 0.0046 | bounce 5 |
| 2.999 | 8967/81920000000 ≈ 1.1 × 10⁻⁷ | bounce 11 |
| 3 and later | 0 | the rest scope |

Each bounce lasts half as long as the one before, so the bounces accumulate at t = 1 + (1 + 1/2 + 1/4 + …) = 3. Without the rest scope `[3ₜ ⇒] : 0`, a read at 3 would have to pass infinitely many bounces and would never finish. Written last, the rest scope wins from 3 onward by order alone. ISN never iterates implicitly, solves equations or caps recursion at a chosen depth. Tools run reads under a step budget supplied by the host and report an unfinished read as unfinished, never as a value.

<sub>[↑ contents](#contents)</sub>

## IV. Free names and units

A name that is bound nowhere is a **free input**. It is neither an error nor a placeholder: like a letter in a formula, it is an input of the description. Readings keep it as a symbol, as in `velocity: falling` or `falling + 1`, until something binds it, and binding some names gives a partly numeric answer. This is why the ball in [I](#i-a-first-stream) runs as written. With two bindings added,

```text
falling: -9.8·t
stopped: 0
```

| *t* | `ball(0ₜ)` |
| --- | --- |
| 1 | `{ velocity: -9.8 }` |
| 1.5 | `{ velocity: -14.7 }` |
| 2 | `{ velocity: 0, mass: empty }` |
| 3 | `{ velocity: speed, mass: empty }` |

**A free boundary gives a conditional reading.** If the ball falls for `dropₜ` instead of `2ₜ`, then at 3 it reads `falling` when drop > 3, `stopped` when drop = 3 and `speed` when drop < 3. The tools derive that split by comparing scope ends with the free name in place of a number. Where the ends are not linear in one free name, they report only that the reading depends on `drop`. The same move turns a vague end into a precise condition:

```text
patient(rₜ) {
    [⇒] : well,
    [3ₜ ⇒ rₜ] : sick,
}
```

On day 100, `patient` reads `well` for r = 10 or 50 and `sick` for r = 100 or 200: exactly when r ≥ 100. Written with `undefinedₜ` in place of `rₜ`, it would read `undefined` on every day from 3 on.

A free name one edit away from a defined name, such as `fallng`, is flagged as a likely typo ([VII.G](#viig-diagnostics)).

**Units are free names too.** `m`, `s` and `N` multiply and divide like any other names, so `(3·m/s)·(2·s)` reads `6·m`. Adding unlike units has no simpler form: `3·m + 2·s` stays as written, and the tools warn of the mismatch. A binding converts:

```text
lbf: 4.448222·N
```

With it, `10·lbf·s + 5·N·s` reads `49.48222·N·s`. That one conversion is the Mars Climate Orbiter loss of 1999: ground software reported thruster impulse in pound-force seconds where newton-seconds were expected, and the resulting trajectory errors built up over the cruise until the spacecraft was lost on arrival at Mars. Open: `m` for metre collides with `m` for mass.

<sub>[↑ contents](#contents)</sub>

## V. Patterns

Patterns are not features. Each one below is ordinary ISN, built from the primitives above; the standard library names the common ones and is written in ISN itself, so every helper can be read and stepped like user code. Cycles ([III.C](#iiic-cycles-and-running-totals)) and rest scopes ([III.D](#iiid-what-never-finishes)) are patterns too.

### V.A. Comparisons instead of `if`

A physical body never pauses mid-trajectory to evaluate an inequality. ISN has no `if`, no comparison operator and no booleans. A comparison is a scope read at a value:

```text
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

`below40(cₜ)` reads 1 exactly when c ≤ 40. The point written last makes `under40(cₜ)` read 1 exactly when c < 40. ISN needs no open brackets: [VIII.H](#viiih-comparisons-are-exact) shows that closed scopes and order express any finite union of intervals exactly.

Tagging a stream's output with `ₜ` turns it into a coordinate. Then a decision is a stream read at another stream's value:

```text
mode() {
    [⇒] : cruise,
    [⇒ 40ₜ] : descent,
}
```

`mode(alt(t)ₜ)` reads `descent` exactly when the altitude is at most 40, and the scope that won is the reason: *`descent`, because alt(t) lies in `[⇒ 40ₜ]`*.

### V.B. Arithmetic helpers

```text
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

Each is exact on rationals: x² is a perfect square, so its square root is exact. `outside` reads 0 inside [lo, hi] and the distance to it outside, which makes an envelope check one stream. `zero(dₜ)` reads 1 exactly when d = 0.

### V.C. Logic as arithmetic

With 0 for false and 1 for true, logic is arithmetic:

```text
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

*And* is `p·q`; *or* is `p + q - p·q`. `breaks(p, q)` reads 1 exactly when *p* holds and *q* does not: when *p implies q* is broken.

### V.D. Events

An event is a point scope:

```text
pulse(aₜ) {
    [⇒] : 0,
    [aₜ] : 1,
}
```

A chain of events is a chain of anchors: `[aₜ + 2ₜ]` happens two units after `aₜ`, wherever `aₜ` lands. An event that never happens sits at ∞ₜ: `pulse(∞ₜ)` reads 0 at every finite coordinate.

### V.E. Running totals and windows

`total` in [III.C](#iiic-cycles-and-running-totals) sums one fixed list. Taking the stream as an input sums any of them:

```text
running(f, aₜ) {
    [aₜ ⇒ aₜ + 1ₜ] : f(aₜ),
    [aₜ + 1ₜ ⇒] : f(aₜ) + running(f, aₜ + 1ₜ),
}
```

`running(xs, 0ₜ)` reads 3, 4, 8, 9 and 14 at 0 through 4, and 8 at 2.5; at 5, `xs` has no value and the read is an error. `f` is passed by name, so `f(aₜ)` reads it at the anchor.

A sliding window is a difference of totals:

```text
window3() {
    [⇒] : total(t) - total(t - 3ₜ),
}
```

`window3` reads 8 at 2 and 10 at 4.

### V.F. Lists and families

A list's length is not a value stored anywhere; it is a question about the list's scopes, which the tools answer ([VII.F](#viif-queries)). A family is one stream per value of an input:

```text
star(k) {
    [⇒] : {
        x: sx(kₜ),
        y: sy(kₜ) + 0.1·t,
    },
}
```

`star(k)` places star *k* at the *k*-th entries of two lists, `sx` and `sy`, drifting upward with *t*. This is how ISN gets a second dimension without a second axis.

### V.G. State machines

A turnstile: 0 is locked, 1 unlocked. A coin unlocks it, a push locks it, and otherwise it keeps its state.

```text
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

Read at whole ticks, `turnstile` reads 0 at 1, 1 at 2 and 3, and 0 at 4 and 5. The state is the stream's own value one tick earlier; the transitions are arithmetic on 0 and 1.

### V.H. Requirement monitors

A requirement becomes a stream that reads 1 wherever it is broken:

```text
engine_off() {
    [⇒] : 0,
    [landedₜ ⇒] : engine(t),
}
```

*After landing, the engine is off*: `engine_off` reads 1 wherever the engine runs after `landed`, a free name until bound. A monitor is an ordinary stream, with readings, provenance and diagnostics like any other. When two requirements set the same output, ISN settles the overlap silently by order, as it settles any overlap; the requirements profile turns such overlaps into errors ([VII.H](#viih-profiles)).

<sub>[↑ contents](#contents)</sub>

## VI. Shorthands

The first draft of this document wrote the ball with helper streams. The long form below is that draft, with the impact moved last:

```text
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

It reads exactly like the short form in [I](#i-a-first-stream), at every coordinate, for every finite anchor. Each step from one to the other is a shorthand, and the tools offer each as a hint only when the rewrite provably changes no reading:

| Long form | Short form | Holds when |
| --- | --- | --- |
| `[xₜ ⇒ xₜ + ∞ₜ]` | `[xₜ ⇒]` | *x* is finite |
| `[−∞ₜ ⇒ ∞ₜ]` | `[⇒]` | always |
| `[aₜ ⇒ aₜ]` | `[aₜ]` | *a* is not the keyword `undefined`: `[undefinedₜ]` is the catcher of [II.D](#iid-gaps-undefined-and-the-terminal-sink) |
| `name() { [⇒] : v }` | `name: v` | always: this defines the shorthand |
| `velocity(aₜ, v)` in a block, where `velocity` is `[xₜ ⇒] : v` | `velocity: v` | *a* lies at or before the start of the enclosing scope |
| `[a ⇒ b] : v`, then `[b ⇒ c] : v` | `[a ⇒ c] : v` | the two are adjacent, and *v* uses neither `progress` nor a read of its own stream at the same coordinate |

[VIII.F](#viiif-hints-preserve-readings) proves each row, and shows that no condition can be dropped. The wrapper row is the subtle one. Inside `[xₜ ⇒ xₜ + 2ₜ]`, `velocity(xₜ + 1ₜ, falling)` reads `{}` at x + 0.5, while `velocity: falling` reads `{ velocity: falling }` there; the hint must not fire, and does not.

**The `xₜ: 1` trap.** `name: value` defines a name, and a definition name takes no subscript. `xₜ: 1` is therefore an error, not a point: the point is `[xₜ] : 1`.

<sub>[↑ contents](#contents)</sub>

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
| `name: v` at top level | `name() { [=>] : v, }` |
| `name: v` or `name(args)` in a stream body | `[=>] : { name: v, }` or `[=>] : { name(args), }` |
| `key: v` in a block | a child `key() { [=>] : v, }`, clipped by the entry's scope |
| `key(args)` in a block | the call, clipped by the entry's scope |
| `[a]`, for any *a* but the keyword `undefined` | `[a => a]` |
| `[undefined_t]` | itself: a core scope that covers only a coordinate with no value ([II.D](#iid-gaps-undefined-and-the-terminal-sink)) |
| `[a =>]` | `[a => inf_t]` |
| `[=> b]` | `[-inf_t => b]` |
| `[=>]` | `[-inf_t => inf_t]` |
| `a => b` in a value | `a + (b - a)*progress` |

Every rule above is a definition, so desugaring changes no reading. The hints in [VII.G](#viig-diagnostics) run it backwards, and only where [VIII.F](#viiif-hints-preserve-readings) proves the reverse step safe.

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

Provenance is not a log kept beside the computation. It is the computation: every read is a choice of winner, and the choices form a tree. Here is the tree for `total` at 2, with `total` written as in [III.C](#iiic-cycles-and-running-totals), its base `[=>] : 0` on line 2 and its step on line 3, and `xs` holding the points for 0, 1 and 2 on lines 2, 3 and 4:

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
    src[".isn source"] --> front["lex, parse,<br/>desugar, resolve"] --> core["core streams<br/>scopes and values only"]
    core --> win["winner(s, c, key)<br/>last covering scope"]
    win --> read["read<br/>value and provenance"]
    win --> check["check<br/>never-wins, gaps,<br/>overlaps, hints"]
    win --> q["queries<br/>upflow, downflow,<br/>read span, inverse"]
```

A checker that used its own idea of precedence could disagree with the reader. Here it cannot, because there is only one idea of precedence, and the proofs in [VIII](#viii-formal-proofs) are about that one function. VISN and the workbench ([XI](#xi-ecosystem-and-roadmap)) are further branches off the same node.

| Module | Does | State |
| --- | --- | --- |
| `num` | exact rationals with ±∞; meaningless results are errors | started: [src/num.rs](src/num.rs) |
| `lex` | Unicode aliases to tokens, with source offsets | planned |
| `parse` | tokens to a syntax tree, per [isn.ebnf](isn.ebnf) | planned |
| `desugar` | shorthands to core ([VII.C](#viic-desugaring)) | planned |
| `resolve` | names, free inputs, anchors and the static rules | planned |
| `read` | winners, readings and provenance ([VII.D](#viid-how-a-reading-is-computed)) | planned |
| `check` | diagnostics ([VII.G](#viig-diagnostics)) | planned |

* **Exact by default.** Readings are exact rationals. Floating point appears only inside the approximate native functions, and is labelled there.
* **The host owns the budget.** The core never caps recursion on its own. The program that hosts it (the CLI, the workbench, a test) passes a step budget, and an exhausted budget is reported as *unfinished*.
* **Every node keeps its span.** Each token, entry and value records the byte range it came from, so diagnostics, provenance and the Unicode display all point at source text.
* **Output is data.** Readings, traces and diagnostics serialize to JSON, so editors and other languages consume them without parsing text.

### VII.F. Queries

Because every reading is a choice of winner, questions about a program are questions about winners. These are planned as queries over the core, not as separate analyses:

| Query | Asks | Example |
| --- | --- | --- |
| read | the value at a coordinate, and the line that supplied it | `total` at 2: 8, from line 3 |
| upflow | everything a reading depends on | the tree in [VII.D](#viid-how-a-reading-is-computed) |
| downflow | every reading that depends on a line | editing `xs` line 3 changes `total` from 1 on |
| read span | which coordinates of one stream another ever reads | below |
| inverse | where a stream takes a value | `mode` is `descent` exactly where alt ≤ 40 |
| coverage | where a stream has a value | `level`: [0, 3] and [5, ∞] |
| ever / never | whether a stream can ever read a value | below |

*Ever / never* has three answers, never two. **Proven never**, when the scopes rule it out for every input. **Found**, with the coordinate and the provenance of the reading. **Unproven**, with the range that was checked. [VIII.I](#viiii-two-counters) shows that the general question has no algorithm, so the third answer cannot be designed away, and an unproven result is never presented as safe.

**A read span, on a real failure.** In December 1999, NASA lost the Mars Polar Lander. Its touchdown sensors produced false momentary signals when the landing legs deployed. The software recorded them as valid touchdown events, and when touchdown sensing was enabled, at about 40 m above the surface, it shut down the engines. NASA's review named this the probable cause ([NASA lesson 938](https://llis.nasa.gov/lesson/938)). In ISN:

```text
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

| Severity | Means | Example |
| --- | --- | --- |
| error | the text has no meaning | `2v` in the language; a self-call moving away from its base |
| warning | the text has a meaning, but probably not the one intended | a declaration that never wins; a gap after the start |
| hint | a simpler spelling that provably reads the same | `[x_t => x_t + inf_t]` to `[x_t =>]` |
| info | a fact worth seeing | free inputs; a call that reads 1_t behind |

What follows is the planned output of `isn check`, one block per severity.

**Errors.** Each one stops the program from being read.

```text
error: `2v` is not a product in the language
 --> bounce.isn:2:20
  |
2 |     [x_t => x_t + (2v/g)_t] : v*(t - x) - g*(t - x)^2/2,
  |                    ^^ a number followed by a name
  |
  = note: juxtaposition belongs to the notation, not the language
  = help: write `2*v`

error: `a/2v` can be read two ways
 --> rate.isn:2:12
  |
2 |     [=>] : a/2v,
  |            ^^^^ a/(2*v), or (a/2)*v?
  |
  = help: write `a/(2*v)` or `(a/2)*v`

error: a definition name takes no subscript
 --> mark.isn:2:5
  |
2 |     x_t: 1,
  |     ^^^ `x` tagged with `_t`
  |
  = help: a value at the point `x` is written `[x_t] : 1`

error: `v` is a number and cannot be called
 --> move.isn:4:16
  |
1 | v: 3
  | ---- `v` is defined here
...
4 |     [x_t =>] : v(t - x),
  |                ^^^^^^^^ parentheses after a name always mean a call
  |
  = help: multiply: `v*(t - x)`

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

error: `a` reads itself at the coordinate it is defining
 --> a.isn:2:12
  |
1 | a() {
2 |     [=>] : a(t) + 1,
  |            ^^^^ same coordinate, and no entry above line 2
  |
  = note: a read at the same coordinate sees only the entries above it
  = help: give it a base, `[=>] : 0`, then read back: `[0_t =>] : a(t - 1_t) + 1`

error: `-inf + inf` has no meaning
 --> edge.isn:2:12
  |
2 |     [=>] : -inf + inf,
  |            ^^^^^^^^^^ no value, not even inf
  |
  = note: so are `1/0` and, provisionally, `0*inf`

error: `running` reads `f` as a stream, but this is a number
 --> sum.isn:7:20
  |
1 | running(f, a_t) {
  |         - called as `f(a_t)` in the body
...
7 |     [=>] : running(xs(t), 0_t),
  |                    ^^^^^ reads `xs` at t
  |
  = help: pass the stream by name: `running(xs, 0_t)`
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

### VII.H. Profiles

A profile is a stricter mode for a setting that needs one. It can only reject programs or raise severities; it never changes what a program means, as SPARK restricts Ada and MISRA restricts C.

| Profile | Adds |
| --- | --- |
| strict | every warning is an error |
| requirements | two scopes that set the same output with different values, and overlap, are an error instead of being settled by order |
| flight | every read must finish within a bound computed before running, so look-back is bounded; every free name must be bound |

<sub>[↑ contents](#contents)</sub>

## VIII. Formal proofs

These are paper proofs about the specification, not about an implementation. They have not been machine-checked; a Lean 4 version is planned in `proofs/`, mirroring the sections below ([XI.D](#xid-proofs-in-lean)). They cover bodies whose values are either all blocks or all plain values; a body that mixes the two is outside them. Each claim is stated in full, and its proof is folded beneath it.

### VIII.A. Definitions

Coordinates are $`\overline{\mathbb{Q}} = \mathbb{Q} \cup \lbrace -\infty, +\infty \rbrace`$, in the usual order. A scope is a closed interval $`[a, b] = \lbrace c \in \overline{\mathbb{Q}} : a \le c \le b \rbrace`$; a point is $`[a, a]`$. After desugaring ([VII.C](#viic-desugaring)), every scope has this form except the catcher `[undefinedₜ]`. That one covers no coordinate in $`\overline{\mathbb{Q}}`$, only a read at a coordinate that has no value, and it is outside these proofs.

A body is a sequence of entries $`E = ((S_1, v_1), \dots, (S_n, v_n))`$, read inside a parent span $`P`$: the whole line at the top level, or the clipped scope of the enclosing entry. The **winner** at $`c`$ is

```math
w_E(c) = \max \lbrace i : c \in S_i \cap P \rbrace
```

and does not exist when the set is empty: a gap. The **prefix** before entry $`w`$ is $`E_{<w} = ((S_1, v_1), \dots, (S_{w-1}, v_{w-1}))`$. The **reading** $`R_E(c)`$ is *no value* when there is no winner; otherwise it is $`v_{w_E(c)}`$ evaluated at $`c`$, where a read of the same stream at $`c`$ itself means $`R_{E_{<w}}(c)`$.

When every value is a block, each key $`k`$ gets a body of its own. $`F_k`$ lists, in entry order, every scope $`T`$ of the child $`k`$ in each $`v_i`$, flattened to $`T \cap S_i \cap P`$ with its value. The block reading at $`c`$ is *no value* when $`w_E(c)`$ does not exist. Otherwise it maps each key $`k`$ for which $`w_{F_k}(c)`$ exists to $`R_{F_k}(c)`$.

### VIII.B. One winner

**Claim.** For every body, parent and coordinate, at most one entry wins. A reading that finishes has exactly one value. A plain value has exactly one supplying line; a block has one per key; a gap has none.

<details>
<summary>Proof</summary>

The set $`\lbrace i : c \in S_i \cap P \rbrace`$ is a subset of $`\lbrace 1, \dots, n \rbrace`$. It is finite, so it is empty or has exactly one maximum.

If the reading finishes, its evaluation is a finite tree of reads. Numbers, keywords and free names are fixed, and each value expression is a function of the reads beneath it. By induction on the height of the tree, every read in it has one value. For blocks, apply the same argument to each $`F_k`$. ∎

</details>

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

### VIII.D. Containment

**Claim.** A child never has a value outside its parent. At any depth of nesting, a key has a value at $`c`$ only if $`c`$ lies in every enclosing scope.

<details>
<summary>Proof</summary>

Every scope in $`F_k`$ has the form $`T \cap S_i \cap P \subseteq S_i \cap P`$, so $`w_{F_k}(c)`$ exists only where some $`S_i \cap P`$ covers $`c`$. A child's own block value is read with the parent $`T \cap S_i \cap P`$. By induction on depth, a key at depth $`d`$ has only scopes inside the intersection of its $`d`$ enclosing scopes. ∎

</details>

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

### VIII.F. Hints preserve readings

**Claim.** Each rewrite in the table in [VI](#vi-shorthands) changes no reading when its condition holds, and none of the conditions can be dropped. Two counterexamples show that the merge needs both of its conditions:

```text
s() {
    [⇒] : 7,
    [0ₜ ⇒ 1ₜ] : s(t) + 1,
    [1ₜ ⇒ 2ₜ] : s(t) + 1,
}
```

At 1, line 4 wins. It reads line 3, which reads line 2, so `s` reads 9. Merged into `[0ₜ ⇒ 2ₜ] : s(t) + 1`, it reads 8. And `[0ₜ ⇒ 1ₜ] : 0 ⇒ 1` followed by `[1ₜ ⇒ 2ₜ] : 0 ⇒ 1` reads 1/2 at 0.5, while the merged `[0ₜ ⇒ 2ₜ] : 0 ⇒ 1` reads 1/4.

<details>
<summary>Proof</summary>

**Infinite end.** `[xₜ ⇒]` desugars to $`[x, +\infty]`$. For finite $`x`$, $`x + \infty = +\infty`$, so the two scopes are equal. For $`x = -\infty`$ the long form computes $`-\infty + \infty`$, an error, while the short form covers everything. The condition is therefore needed.

**Whole span, point, named constant.** Each short form desugars to exactly the long form ([VII.C](#viic-desugaring)), so the cores are identical. For the point, this holds for every *a* except the keyword `undefined`: `[undefinedₜ]` is a core scope of its own, while `[undefinedₜ ⇒ undefinedₜ]` has unknown coverage.

**Wrapper.** Let `velocity` be `[xₜ ⇒] : v`, called as `velocity(aₜ, v)` in a block entry with scope $`S`$ inside $`P`$. The call contributes to $`F_{\text{velocity}}`$ the scope $`[a, +\infty] \cap S \cap P`$ with value $`v`$. The shorthand `velocity: v` contributes $`[-\infty, +\infty] \cap S \cap P = S \cap P`$ with the same value. The two are equal exactly when $`S \cap P \subseteq [a, +\infty]`$: when $`a`$ lies at or before the start of $`S \cap P`$, or $`S \cap P`$ is empty. Inside `[xₜ ⇒ xₜ + 2ₜ]`, `velocity(xₜ + 1ₜ, falling)` has $`a = x + 1`$, so at $`x + 0.5`$ the call gives `{}` and the shorthand gives `{ velocity: falling }`.

**Merge.** Replace entries $`i`$ and $`i+1`$, `[a ⇒ b] : v` and `[b ⇒ c] : v`, by one entry `[a ⇒ c] : v` at position $`i`$. Since $`[a, b] \cup [b, c] = [a, c]`$, the merged entry covers exactly what the pair covered. Later entries move up one place but keep their order. So at every coordinate, the winner is the same entry, or the merged entry where one of the pair won.

The value $`v`$ is evaluated at the same coordinate, so it is the same unless it depends on which entry holds it. There are two ways it can:

- through `progress`, which is measured across the entry's own scope;
- through a same-coordinate self-read, which sees the prefix before its entry. Entry $`i+1`$'s prefix contains entry $`i`$; the merged entry's prefix does not.

Excluding both leaves equal readings. The counterexamples above show that each exclusion is needed. ∎

</details>

### VIII.G. Termination

Let a stream read itself from an entry whose scope starts at $`b`$. A **shifted** self-read moves a fixed step $`\delta > 0`$ toward that start. It either reads at $`c - \delta`$, as `total` does, or calls a copy whose recursive scope starts at $`b + \delta`$, as `x(aₜ)` does in [III.B](#iiib-reading-behind-and-ahead). Either way, the distance $`c - b`$ shrinks by $`\delta`$. Define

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

Four consequences shape the language:

* **Moving away never finishes.** Suppose each call increases $`c - b`$, and no entry written after the recursive one covers part of its scope. Then the recursive entry wins everywhere in its scope, every read lands back inside it, and the base is never reached. This is the error in [III.B](#iiib-reading-behind-and-ahead). It depends on which side of the recursive scope the base lies, not on the sign of the shift. Without the second condition, a later entry can stop the chain, so no error is reported.
* **Shrinking steps need a rest scope.** The anchors of `bounce` are $`1 + 2(1 - 2^{-m})`$, which approach 3. A read at 3 or later lies in every copy's recursive scope and passes infinitely many anchors, so no measure exists. This is why `drop` ends with `[3ₜ ⇒] : 0` ([III.D](#iiid-what-never-finishes)).
* **Cycles through several streams need their own measure.** If `a` reads `b(t + 1ₜ)` and `b` reads `a(t + 1ₜ)`, neither stream reads itself, yet the pair never finishes. A loop at one coordinate is caught as an error ([VII.D](#viid-how-a-reading-is-computed)). Any other cycle needs a measure across the whole cycle; without one, the step budget applies.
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

`under40` in [V.A](#va-comparisons-instead-of-if) is the case $`U = [-\infty, 40)`$. This is why ISN needs no open brackets.

### VIII.I. Two counters

**Claim.** Without a step budget, ISN can simulate any two-counter machine. So no algorithm decides, for every stream, whether it ever reads *no value*.

Take a machine with instructions $`1, \dots, h`$ and counters $`A`$ and $`B`$ starting at 0. Instruction $`h`$ is HALT. Every other instruction is either INC($`r`$, $`j`$), which adds 1 to counter $`r`$ and goes to $`j`$, or JZDEC($`r`$, $`j`$, $`k`$), which goes to $`j`$ if $`r`$ is 0 and otherwise subtracts 1 and goes to $`k`$. Using `zero` from [V.B](#vb-arithmetic-helpers), let

```math
\mathit{is}_i = \mathrm{zero}\big((q(t - 1_t) - i)_t\big), \qquad z_r = \mathrm{zero}\big(r(t - 1_t)_t\big).
```

```text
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

At a coordinate $`t`$ that is not whole, each read steps back by 1 until it lands in $`[0, 1)`$, where the bases answer. So $`q(t) = q(\lfloor t \rfloor)`$. Every read finishes, by [VIII.G](#viiig-termination) with $`\delta = 1`$.

`gap_at_h` has a value only at coordinates up to $`h - 1`$. So `probe` has no value at $`t`$ exactly when $`q(t) = h`$, that is, when the machine has halted within $`\lfloor t \rfloor`$ steps. Asking whether `probe` ever reads *no value* is asking whether the machine halts. For two-counter machines that question is undecidable (Minsky, 1967). ∎

</details>

The same move states open problems. A stream that steps the Collatz map from $`n`$ and reads *no value* on reaching 1 does so for every $`n`$ exactly when the Collatz conjecture holds. This is why *ever / never* in [VII.F](#viif-queries) has a third answer, *unproven*.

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

<sub>[↑ contents](#contents)</sub>

## IX. Related work

ISN was conceived without reference to existing formalisms. Each neighbour below was found afterwards, and each does its own job better than ISN does:

| Neighbour | Shares with ISN | Where ISN differs |
| --- | --- | --- |
| The CSS cascade | later declarations win, property by property | the cascade runs over scopes on an axis, and every value keeps its source |
| Hybrid automata (Henzinger, 1996) | continuous flows and discrete jumps in one model | pieces are overlapping scopes settled by order, not guarded transitions between modes |
| Fran (Elliott and Hudak, 1997) | values as functions of time | an event is a point scope, not a combinator |
| Lustre, Esterel and SCADE | streams with explicit delays; certified code generation | a delay is a shifted anchor, and the axis is dense, not a clock |
| Vélus (Bourke et al., 2017) | a Lustre compiler verified in Coq | ISN's proofs are on paper so far ([VIII](#viii-formal-proofs)) |
| Lola (D'Angelo et al., 2005) and RTLola | stream specifications used as runtime monitors | a monitor is an ordinary stream, with provenance ([V.H](#vh-requirement-monitors)) |
| Signal Temporal Logic (Maler and Nickovic, 2004) | properties of signals over dense time | ISN describes behaviour; a property is a stream that reads 1 where it breaks |
| NASA's FRET | structured requirements translated to temporal logic | the requirement and the model are one text |
| DMN decision tables (Calvanese et al., 2016) | gap and overlap checks over rule tables | the same checks over scopes on an axis ([VIII.J](#viiij-static-checks-are-exact)) |
| Sketch-n-Sketch (Chugh et al., 2016) | editing the output edits the program | planned for VISN ([XI.A](#xia-visn)) |
| Hazel (Omar et al., 2019) | incomplete programs still have meaning | free names play the part of holes ([IV](#iv-free-names-and-units)) |
| Bret Victor, *Inventing on Principle* (2012) | every change seen immediately | the aim of the workbench ([XI.B](#xib-the-workbench)) |

ISN wins no single row. What it attempts is the combination: one text that is read as a requirement, run as a model, drawn as a plot and checked as a monitor, under one rule of precedence.

<sub>[↑ contents](#contents)</sub>

## X. Known limitations

* **Rate laws are approximate unless solved.** Nesting carries state between scopes exactly, but the motion inside each scope comes from its formula. A law with no known closed form is approximated piece by piece, and someone has to choose the width of the pieces.
* **Accumulation needs a rest scope.** Zeno behaviour never finishes without one ([VIII.G](#viiig-termination)). The core will not iterate, solve or cap recursion on its own.
* **Same-instant feedback is rejected.** Algebraic loops are errors. Solving them belongs in a library.
* **Look-back can be expensive.** A read at *t* may walk back to its base. The memo shares that work across reads, but one cold read of `total` at 10⁶ makes about 10⁶ reads. Only the flight profile bounds it ([VII.H](#viih-profiles)).
* **Conflicting requirements are settled silently.** Overlapping scopes are settled by order. That is the point of ISN, but when two requirements disagree, it hides the disagreement. The requirements profile makes it an error.
* **One behaviour, not a set.** A stream describes one behaviour for each binding of its inputs. Nondeterminism, and reasoning over every possible behaviour, as reachability analysis does for hybrid automata, go only as far as free names reach.
* **One axis.** Several progressions are written as streams with value inputs, such as a family `star(k)` read over a list's coordinates ([V.F](#vf-lists-and-families)). There is no second subscript.
* **Some questions have no general answer.** Whether a stream ever reaches a gap is undecidable ([VIII.I](#viiii-two-counters)). Tools check up to a horizon and say so.
* **Units are only symbols.** They multiply, cancel and convert, but there are no dimension types, and `m` for metre collides with `m` for mass.
* **Readability is unmeasured.** The motivation is that placement is easier to read than conditional logic. That has not been tested, nor has the scale at which dense, industrial descriptions bring the friction back.
* **Not yet executable.** Until the reference implementation lands, every reading in this document was computed by hand or in a throwaway harness. The [roadmap](ROADMAP.md) turns each one into a test.

<sub>[↑ contents](#contents)</sub>

## XI. Ecosystem and roadmap

ISN is the base of three projects. Each depends only on the ones above it:

| Repository | Holds | Builds on | State |
| --- | --- | --- | --- |
| `umayl/isn`, this one | the specification, [grammar](isn.ebnf), reference implementation in Rust, and proofs | nothing | specification written; core started |
| `umayl/visn` | views written in ISN's own syntax | `isn` | planned |
| `umayl/isn-workbench` | an editor and inspector: Flutter over the Rust core | `isn`, `visn` | planned |

A site, isn-lang.org, is planned for when there is something to run. The [roadmap](ROADMAP.md) lists every task, the test that will close it and what is done.

### XI.A. VISN

A view is an ISN stream whose keys are visual. VISN adds a vocabulary, not syntax:

```text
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

The dot turns red for the one instant of impact. Per-key precedence keeps its position and its shape: the point overrides `fill` and nothing else. The planned keys are `mark` (`dot`, `line` or `text`), `x`, `y`, `z`, `size`, `fill` and `text`. A view is read, traced and checked by the same rules as any stream, so a mark that never appears is a declaration that never wins.

### XI.B. The workbench

The workbench is where the queries in [VII.F](#viif-queries) become things to touch. It is a minimal, dark surface on which you scrub along the axis and watch readings change. Clicking a value shows the line that won it, and the trail behind that line. Dragging a drawn mark edits the text that placed it. Every choice made in a session stays in a trail that can be walked back. The workbench adds no meaning: everything it shows is a query over the same winners.

### XI.C. Benchmarks

Benchmarks will be added here once the core is built, and not before. Planned measurements:

- read throughput, cold and memoised;
- check time against the number of entries, to confirm $`O(n \log n)`$;
- the cost of exact rationals against floating point;
- the same descriptions written in established tools.

Until those numbers exist, this document makes no claim about speed.

### XI.D. Proofs in Lean

[VIII](#viii-formal-proofs) will be mechanised in Lean 4, in `proofs/`, one file per section, starting with the definitions, the swap lemma and termination.

<sub>[↑ contents](#contents)</sub>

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

**24 December 2026.** This revision.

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

<sub>[↑ contents](#contents)</sub>

## Conclusion

Conventional notation often spends the reader's attention on syntax instead of structure. ISN makes the opposite bet: two facts, where a value holds and which declaration wins, are enough to describe change, continuous or discrete, without conditional gates. It treats logic not as a series of gates, but as structural geography along a universal axis of progression.

A falling ball, a recurrence, a traffic cycle, a running total, a state machine and a comparison are each one stream, written by placement and order alone. Because every reading is a choice of winner, the same text answers where its values come from, where it is wrong, and what it looks like.

Whether that holds at industrial scale, and whether people really read it faster, are the questions the implementation and the workbench exist to answer.

## Acknowledgements

The interval-scoped notation, its container syntax and its priority rules were conceived independently, from first principles, as a response to the visual overhead, hidden discontinuities and structural ambiguities of traditional calculus pedagogy. The related systems in [IX](#ix-related-work) were consulted afterwards, to place the design and to borrow test cases. The Mars Polar Lander account in [VII.F](#viif-queries) follows NASA's public lesson learned.
