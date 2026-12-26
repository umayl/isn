# ISN proofs

This Lean 4.37.1 project formalizes the model in [README VIII](../README.md#viii-formal-proofs).
It does not verify the Rust reader or parser.

From `proofs/`, with elan installed:

```text
lake exe cache get
lake build
lake env lean Check.lean
```

The cache command is only needed if the pinned Mathlib artifacts are missing. On
memory-constrained machines, set `LEAN_NUM_THREADS=1` before building. `IsnProofs.lean`
imports all ten sections, and `Check.lean` prints the axioms of their main statements.

`IsnProofs.ParentCounterexample` is included in the normal build. It proves that
disjointness only within the initial parent does not ensure equal plain readings in
the model. The model admits its parameterless stream query with an arbitrary parent;
reachability of that exact query in the reference reader is not established.
Parameterless stream reads in the reader reset the clip rather than inherit it.

The reader has a related reachable example, checked by `tests/parent_swap.rs`:
`outer` at 0 calls `s(0)` inside `[0ₜ]`, and `s` reads `h` at a shifted coordinate.
Swapping the scopes `[⇒]` and `[1ₜ]` in `s` changes the result from 8 to 9.
They are disjoint inside the initial parent `[0ₜ]`, but overlap outside it. This
test is evidence about the reader, not a proof that it implements the Lean model.

| Section | What is formalized | Limits and assumptions |
| --- | --- | --- |
| A — Definitions | Extended rationals, closed scopes, winners, prefixes, plain readings and per-key flattening. | Inputs are already substituted. Catchers, mixed bodies, and the reference reader's loop and empty-prefix diagnostics are outside the model. Blocks take the key reading as a parameter. |
| B — One winner | Unique maximum and supplying entry; determinism of finished plain reads; one winner per present block key and none in a gap. | No termination assertion; supplying indices refer to the modeled body, not source locations. |
| C — Swaps | Winner and same-coordinate prefix invariance outside the overlap; guarded plain-read equivalence and disjoint permutations; invariance of flattened key coverage; counterexample to initial-parent disjointness. | Unguarded plain equivalence uses globally disjoint scopes; guarded equivalence tests the overlap within each query's parent. The counterexample's exact initial query has not been shown reachable in the reader. The block equality assumes a key reader that depends only on the local covering entries. |
| D — Containment | A covered path at any depth lies inside its enclosing scopes, including the parent. | This is a statement about scope coverage, not evaluation success. |
| E — Layers | Winner offsets, prefix behavior, guarded plain-read locality, grouping, and the per-key winner formula. | The block result is about flattened winners. |
| F — Hints | Core equalities for scope and constant shorthands; wrapper condition and counterexample; plain merge equivalence and counterexamples. | The undefined catcher is not modeled. The wrapper uses a coverage-local key reader. Merge requires ordered endpoints and excludes both same-coordinate self-reads and dependence on progress, including via calls inheriting the clipped span. |
| G — Termination | Termination under a well-founded cross-stream dependency and a positive lower bound on finite shifted steps; chain length bound with a uniform entry cap; counterexample to the proposed distinct-query bound in the model. | The model does not define memo keys, and its no-input calls inherit a parent where the reader resets it, so the counterexample is not a counterexample to the reader's memo bound. No general treatment of the listed consequences. The unconditional wording fails for infinite starts or coordinates; `m_never` and `x_never` exhibit non-finishing reads. |
| H — Comparisons | A closed-scope stream reads exactly the indicator of a finite union of intervals. | The construction uses closed endpoint hulls; endpoints added by hulls of empty intervals are canceled by the point overrides. |
| I — Two counters | Simulation of well-formed machines and equivalence between halting and a `probe` reading of no value at some finite coordinate. | Neither the undecidability of machine halting nor a statement quantifying over infinite coordinates is formalized. The simulation is in the model, not a proof about parsed source. |
| J — Static checks | Anchor invariance of the four checks, preservation under clipping, and coverage/winner constancy on at most `4n + 1` pieces. | The executable sort/heap sweep and its `O(n log n)` bound are not formalized. |
