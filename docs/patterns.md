# ISN patterns

These are ordinary ISN definitions, not additional language features. The
examples below are read by `tests/patterns.rs`.

## Inputs, arithmetic, and coordinate lookups

```isn
position(x) {
    [0ₜ ⇒ 2ₜ] : x,
}

between(a, b, fraction): a + (b - a)·fraction

coordinate(n): n·1ₜ
first: coordinate(0)
second: coordinate(1)

measurements() {
    [first] : 12,
    [second] : 20,
}

running(f, aₜ) {
    [aₜ ⇒ aₜ + 1ₜ] : f(aₜ),
    [aₜ + 1ₜ ⇒] : f(aₜ) + running(f, aₜ + 1ₜ),
}

anchored(aₜ, v) {
    [aₜ ⇒ aₜ + 1ₜ] : v,
    [aₜ + 1ₜ ⇒] : v + 10,
}

sample(v) {
    [0ₜ] : v,
    [1ₜ] : v + 10,
}
sample_seven() {
    [⇒] : sample(7),
}
next_sample(c): sample_seven((c + 1)ₜ)

open_value: unknown + 1
marked() {
    [marker] : 3,
}
marked_or_four() {
    [⇒] : 4,
    [marker] : 3,
}
```

`position(1)` read at 1 gives 1; read at 3, it has no value. The input
and the coordinate are independent: `position(1)` read at 2 still gives 1.
Passing the coordinate as the input is a choice made by the caller, not an
implicit current-position variable.

`between(12, 20, 1/4)` reads 14. It is an arithmetic expression; ISN does
not interpolate a scope automatically.

`measurements(first)` reads 12 and `measurements(second)` reads 20.
`first` and `second` are ordinary names bound to distinct coordinates; the
lookup is an ordinary point stream, not a built-in dictionary. Using the
same coordinate twice would make the later entry win.

`running(measurements, 0ₜ)` reads 12 at 0 and 32 at 1. Its recursive call
shifts the anchor by one; it samples `measurements` at the anchor. The
coordinate being read and the anchor are not the same thing. The
general-purpose definition also lives in `stdlib/streams.isn`.

For an anchor-relative stream, shifting its anchor shifts its scopes:
`anchored(0ₜ, 7)` at 0 reads 7, while `anchored(-1ₜ, 7)` at 0 reads 17.
This changes the anchor, not the coordinate of the read; fixed scopes do
not move with the anchor.

`sample(7)` read at 0 gives 7. `next_sample(0)` read at 0 gives 17:
the parameterless `sample_seven` wrapper is read at 1, so its call to
`sample(7)` is read there too. This demonstrates a shifted read with a fixed
argument; it does not establish a general syntax for choosing both arbitrary
arguments and an independent coordinate.

`open_value` reads `unknown + 1` until `unknown` is bound. An unbound name
remains an input rather than becoming zero or causing an error.
At coordinate 2, `marked` reads `3 when marker = 2; no value otherwise`.
The condition states which value of the free input makes the point cover
the requested coordinate.
