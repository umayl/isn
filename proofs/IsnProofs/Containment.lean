import IsnProofs.Defs

/-!
# VIII.D. Containment

**Claim.** A child never has a value outside its parent. At any depth of nesting, a key has a
value at `c` only if `c` lies in every enclosing scope.

A value is a leaf or a block whose children are again values. The body of a key path is
built by flattening, one key at a time, as in VIII.A: `F_k` lists every scope `T` of the
child `k` in each entry `(S_i, v_i)`, flattened to `T ∩ S_i ∩ P`.
-/

namespace Isn

/-- A value: a leaf, or a block of children, each a key, a scope and a value. -/
inductive Val (K W : Type) where
  | leaf (w : W)
  | block (ch : List (K × Scope × Val K W))

namespace Val

variable {K W : Type}

/-- The children of a value: none for a leaf. -/
def children : Val K W → Block K (Val K W)
  | leaf _ => []
  | block ch => ch

end Val

variable {K W : Type} [DecidableEq K]

/-- `F_k` for a body of values. -/
def flatV (E : Body (Val K W)) (P : Scope) (k : K) : Body (Val K W) :=
  flat (E.map fun e => (e.1, e.2.children)) P k

/-- The key path `ks` has a value at `c` in the body `E` read inside `P`: each body along the
path has a winner at `c`. The empty path is the stream itself. -/
def HasValue : List K → Body (Val K W) → Scope → QBar → Prop
  | [], E, P, c => winner E P c ≠ ⊥
  | k :: ks, E, P, c => winner E P c ≠ ⊥ ∧ HasValue ks (flatV E P k) P c

/-- `Encl v ks Ts`: following the keys `ks` down from `v` passes through children with the
scopes `Ts`, the enclosing scopes of the key path. -/
inductive Encl : Val K W → List K → List Scope → Prop
  | nil (v : Val K W) : Encl v [] []
  | cons {ch : List (K × Scope × Val K W)} {k : K} {T : Scope} {u : Val K W} {ks : List K}
      {Ts : List Scope} : (k, T, u) ∈ ch → Encl u ks Ts → Encl (.block ch) (k :: ks) (T :: Ts)

theorem mem_flatV {E : Body (Val K W)} {P : Scope} {k : K} {x : Scope × Val K W} :
    x ∈ flatV E P k ↔
      ∃ e ∈ E, ∃ T, (k, T, x.2) ∈ e.2.children ∧ x.1 = T.inter (e.1.inter P) := by
  unfold flatV
  rw [mem_flat]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, T, hT, hx⟩
    exact ⟨e, he, T, hT, hx⟩
  · rintro ⟨e, he, T, hT, hx⟩
    exact ⟨_, ⟨e, he, rfl⟩, T, hT, hx⟩

/-- Every scope in `F_k` lies inside `S_i ∩ P` for an entry `i` that has the child `k`. -/
theorem child_inside_parent {E : Body (Val K W)} {P : Scope} {k : K} {x : Scope × Val K W}
    (hx : x ∈ flatV E P k) : ∃ e ∈ E, ∃ T, (k, T, x.2) ∈ e.2.children ∧
      ∀ c ∈ x.1, c ∈ T ∧ c ∈ e.1 ∧ c ∈ P := by
  obtain ⟨e, he, T, hT, hx1⟩ := mem_flatV.1 hx
  refine ⟨e, he, T, hT, fun c hc => ?_⟩
  rw [hx1] at hc
  simpa using hc

theorem exists_entry_of_winner {V : Type*} {E : Body V} {P : Scope} {c : QBar}
    (h : winner E P c ≠ ⊥) : ∃ e ∈ E, c ∈ e.1 ∧ c ∈ P := by
  obtain ⟨w, hw⟩ := WithBot.ne_bot_iff_exists.1 h
  obtain ⟨-, -, e, he, hc⟩ := winner_entry hw.symm
  exact ⟨e, List.mem_of_getElem? he, hc⟩

/-- **VIII.D, one level.** A child never has a value outside its parent: `w_{F_k}(c)` exists
only where some `S_i ∩ P` covers `c`, through an entry that has the child `k`. -/
theorem child_value_inside {E : Body (Val K W)} {P : Scope} {k : K} {c : QBar}
    (h : winner (flatV E P k) P c ≠ ⊥) :
    ∃ e ∈ E, ∃ T u, (k, T, u) ∈ e.2.children ∧ c ∈ T ∧ c ∈ e.1 ∧ c ∈ P := by
  obtain ⟨x, hx, hc, -⟩ := exists_entry_of_winner h
  obtain ⟨e, he, T, hT, hin⟩ := child_inside_parent hx
  exact ⟨e, he, T, x.2, hT, hin c hc⟩

/-- **VIII.D.** At any depth of nesting, a key path has a value at `c` only if `c` lies in the
parent `P`, in the scope `S_i` of an entry, and in every enclosing scope `T₁, …, T_d` of the
children along the path. -/
theorem containment : ∀ (ks : List K) {E : Body (Val K W)} {P : Scope} {c : QBar},
    HasValue ks E P c →
      ∃ e ∈ E, ∃ Ts, Encl e.2 ks Ts ∧ c ∈ e.1 ∧ c ∈ P ∧ ∀ T ∈ Ts, c ∈ T
  | [], E, P, c, h => by
    obtain ⟨e, he, hc⟩ := exists_entry_of_winner h
    exact ⟨e, he, [], .nil _, hc.1, hc.2, by simp⟩
  | k :: ks, E, P, c, h => by
    obtain ⟨x, hx, Ts, hen, hcx, hcP, hTs⟩ := containment ks h.2
    obtain ⟨e, he, T, hT, hin⟩ := child_inside_parent hx
    obtain ⟨hcT, hce, -⟩ := hin c hcx
    refine ⟨e, he, T :: Ts, ?_, hce, hcP, ?_⟩
    · rcases e with ⟨S, _ | ch⟩
      · simp [Val.children] at hT
      · exact .cons hT hen
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hcT, hTs⟩

end Isn
