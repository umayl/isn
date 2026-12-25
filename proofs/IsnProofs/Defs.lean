import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Order.WithBot
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

/-!
# VIII.A. Definitions

Coordinates, scopes, bodies, winners, prefixes and readings, as in README section VIII.A.

The reading semantics covers plain values. A value is an expression with
literals, `t`, `progress`, arbitrary operations, reads of a stream without inputs
at a coordinate, and calls of a stream with inputs at the current coordinate.
A program maps a stream name and its argument readings to its body: the inputs
are already substituted (a shallow embedding), so scope endpoints may depend on
the inputs but not on reads. Blocks are modelled at the level of winners, through
the flattening `F_k` of VIII.A (`flat`), with the reading of each `F_k` left as a
parameter.

A reading that finishes is a finite derivation (`Read`). A read that does not
finish has no derivation. The reference reader reports a loop at one coordinate as
an error instead, and a same-coordinate read that finds no entry in the prefix as
an error; VIII.A gives no value in both cases. Those differences are outside
these files.
-/

namespace Isn

/-! ## Coordinates -/

/-- `ℚ̄ = ℚ ∪ {−∞, +∞}` in the usual order: `⊥` is `−∞` and `⊤` is `+∞`. -/
abbrev QBar := WithBot (WithTop ℚ)

/-- The finite coordinate `x`. -/
abbrev QBar.ofRat (x : ℚ) : QBar := ((x : WithTop ℚ) : WithBot (WithTop ℚ))

namespace QBar

/-- Addition (II.F): `x + ∞ = ∞` for finite `x`; `−∞ + ∞` is an error (`none`). -/
def add : QBar → QBar → Option QBar
  | some (some x), some (some y) => some (ofRat (x + y))
  | none, some none => none
  | some none, none => none
  | none, _ => some none
  | _, none => some none
  | some none, _ => some (some none)
  | _, some none => some (some none)

/-- Negation. -/
def neg : QBar → QBar
  | none => some none
  | some none => none
  | some (some x) => ofRat (-x)

/-- Subtraction, `x + (−y)`. -/
def sub (x y : QBar) : Option QBar := add x (neg y)

/-- The sign of a coordinate. -/
def sgn : QBar → ℤ
  | none => -1
  | some none => 1
  | some (some x) => if 0 < x then 1 else if x < 0 then -1 else 0

/-- Multiplication (II.F): `0·∞` is an error. -/
def mul : QBar → QBar → Option QBar
  | some (some x), some (some y) => some (ofRat (x * y))
  | x, y => if sgn x * sgn y = 1 then some ⊤ else if sgn x * sgn y = -1 then some ⊥ else none

@[simp] theorem add_ofRat (x y : ℚ) : add (ofRat x) (ofRat y) = some (ofRat (x + y)) := rfl
@[simp] theorem sub_ofRat (x y : ℚ) : sub (ofRat x) (ofRat y) = some (ofRat (x - y)) := by
  simp [sub, neg, add, sub_eq_add_neg]
@[simp] theorem mul_ofRat (x y : ℚ) : mul (ofRat x) (ofRat y) = some (ofRat (x * y)) := rfl

theorem add_top_of_ofRat (x : ℚ) : add (ofRat x) ⊤ = some ⊤ := rfl
theorem add_bot_top : add ⊥ ⊤ = none := rfl
theorem add_top_top : add ⊤ ⊤ = some ⊤ := rfl

@[simp] theorem ofRat_le_ofRat {x y : ℚ} : ofRat x ≤ ofRat y ↔ x ≤ y := by
  unfold ofRat
  rw [WithBot.coe_le_coe, WithTop.coe_le_coe]

@[simp] theorem ofRat_lt_ofRat {x y : ℚ} : ofRat x < ofRat y ↔ x < y := by
  unfold ofRat
  rw [WithBot.coe_lt_coe, WithTop.coe_lt_coe]

@[simp] theorem ofRat_inj {x y : ℚ} : ofRat x = ofRat y ↔ x = y := by
  unfold ofRat
  rw [WithBot.coe_inj, WithTop.coe_inj]

@[simp] theorem ofRat_ne_bot (x : ℚ) : ofRat x ≠ ⊥ := WithBot.coe_ne_bot

@[simp] theorem ofRat_ne_top (x : ℚ) : ofRat x ≠ ⊤ := by
  unfold ofRat
  intro h
  exact WithTop.coe_ne_top (WithBot.coe_inj.1 h)

@[simp] theorem ofRat_lt_top (x : ℚ) : ofRat x < ⊤ := lt_top_iff_ne_top.2 (ofRat_ne_top x)

@[simp] theorem bot_lt_ofRat (x : ℚ) : ⊥ < ofRat x := bot_lt_iff_ne_bot.2 (ofRat_ne_bot x)

@[simp] theorem not_top_le_ofRat (x : ℚ) : ¬ (⊤ : QBar) ≤ ofRat x := not_le.2 (ofRat_lt_top x)

@[simp] theorem not_ofRat_le_bot (x : ℚ) : ¬ ofRat x ≤ ⊥ := not_le.2 (bot_lt_ofRat x)

end QBar

/-! ## Scopes -/

/-- A closed scope `[lo, hi] = {c : lo ≤ c ≤ hi}`. -/
structure Scope where
  lo : QBar
  hi : QBar
  deriving DecidableEq

namespace Scope

instance : Membership QBar Scope := ⟨fun S c => S.lo ≤ c ∧ c ≤ S.hi⟩

theorem mem_def {S : Scope} {c : QBar} : c ∈ S ↔ S.lo ≤ c ∧ c ≤ S.hi := Iff.rfl

instance (c : QBar) (S : Scope) : Decidable (c ∈ S) :=
  inferInstanceAs (Decidable (S.lo ≤ c ∧ c ≤ S.hi))

/-- The whole line `[−∞, +∞]`. -/
def line : Scope := ⟨⊥, ⊤⟩

@[simp] theorem mem_line (c : QBar) : c ∈ line := ⟨bot_le, le_top⟩

/-- Clipping: `S ∩ T` is again a closed scope. -/
def inter (S T : Scope) : Scope := ⟨max S.lo T.lo, min S.hi T.hi⟩

@[simp] theorem mem_inter {S T : Scope} {c : QBar} : c ∈ S.inter T ↔ c ∈ S ∧ c ∈ T := by
  simp only [mem_def, inter, max_le_iff, le_min_iff]
  tauto

@[simp] theorem inter_line (S : Scope) : S.inter line = S := by
  cases S
  simp only [inter, line, max_eq_left bot_le, min_eq_left le_top]

end Scope

/-! ## Bodies and winners -/

/-- A body: a sequence of entries, each a scope with a value. -/
abbrev Body (V : Type*) := List (Scope × V)

section Winner

variable {V : Type*}

/-- Entry `i` (counted from 1) covers `c` inside the parent `P`: `c ∈ S_i ∩ P`. -/
def Covers (E : Body V) (P : Scope) (c : QBar) (i : ℕ) : Prop :=
  1 ≤ i ∧ ∃ e, E[i - 1]? = some e ∧ c ∈ e.1 ∧ c ∈ P

open Classical in
/-- `{i : c ∈ S_i ∩ P}`. -/
noncomputable def coverSet (E : Body V) (P : Scope) (c : QBar) : Finset ℕ :=
  (Finset.Icc 1 E.length).filter (Covers E P c)

/-- The winner `w_E(c) = max {i : c ∈ S_i ∩ P}`; `⊥` when the set is empty (a gap). -/
noncomputable def winner (E : Body V) (P : Scope) (c : QBar) : WithBot ℕ :=
  (coverSet E P c).max

/-- The prefix `E_{<w}` before entry `w`. -/
def prefixBefore (E : Body V) (w : ℕ) : Body V := E.take (w - 1)

theorem Covers.le_length {E : Body V} {P : Scope} {c : QBar} {i : ℕ} (h : Covers E P c i) :
    i ≤ E.length := by
  obtain ⟨h1, e, he, -⟩ := h
  have := (List.getElem?_eq_some_iff.1 he).1
  omega

theorem mem_coverSet {E : Body V} {P : Scope} {c : QBar} {i : ℕ} :
    i ∈ coverSet E P c ↔ Covers E P c i := by
  classical
  unfold coverSet
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨⟨h.1, h.le_length⟩, h⟩

theorem winner_eq_coe {E : Body V} {P : Scope} {c : QBar} {w : ℕ} :
    winner E P c = w ↔ Covers E P c w ∧ ∀ j, Covers E P c j → j ≤ w := by
  unfold winner
  constructor
  · intro h
    refine ⟨mem_coverSet.1 (Finset.mem_of_max h), fun j hj => ?_⟩
    exact Finset.le_max_of_eq (mem_coverSet.2 hj) h
  · rintro ⟨hw, hmax⟩
    refine le_antisymm (Finset.max_le fun j hj => ?_) (Finset.le_max (mem_coverSet.2 hw))
    exact WithBot.coe_le_coe.2 (hmax j (mem_coverSet.1 hj))

theorem winner_eq_bot {E : Body V} {P : Scope} {c : QBar} :
    winner E P c = ⊥ ↔ ∀ i, ¬ Covers E P c i := by
  unfold winner
  rw [Finset.max_eq_bot, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_coverSet]

theorem winner_cases (E : Body V) (P : Scope) (c : QBar) :
    winner E P c = ⊥ ∨ ∃ w : ℕ, winner E P c = w := by
  by_cases h : winner E P c = ⊥
  · exact Or.inl h
  · obtain ⟨w, hw⟩ := WithBot.ne_bot_iff_exists.1 h
    exact Or.inr ⟨w, hw.symm⟩

theorem winner_of_not_mem {E : Body V} {P : Scope} {c : QBar} (h : c ∉ P) :
    winner E P c = ⊥ :=
  winner_eq_bot.2 fun _ hi => by obtain ⟨-, -, -, -, hP⟩ := hi; exact h hP

theorem Covers.entry {E : Body V} {P : Scope} {c : QBar} {i : ℕ} (h : Covers E P c i) :
    ∃ e, E[i - 1]? = some e ∧ c ∈ e.1 ∧ c ∈ P := h.2

theorem winner_entry {E : Body V} {P : Scope} {c : QBar} {w : ℕ} (h : winner E P c = w) :
    1 ≤ w ∧ w ≤ E.length ∧ ∃ e, E[w - 1]? = some e ∧ c ∈ e.1 ∧ c ∈ P := by
  have hc := (winner_eq_coe.1 h).1
  exact ⟨hc.1, hc.le_length, hc.2⟩

/-- A winner lies inside the parent. -/
theorem winner_mem {E : Body V} {P : Scope} {c : QBar} {w : ℕ} (h : winner E P c = w) : c ∈ P := by
  obtain ⟨-, -, -, -, -, hP⟩ := winner_entry h
  exact hP

theorem covers_append {E F : Body V} {P : Scope} {c : QBar} {i : ℕ} :
    Covers (E ++ F) P c i ↔
      (i ≤ E.length ∧ Covers E P c i) ∨ (E.length < i ∧ Covers F P c (i - E.length)) := by
  unfold Covers
  constructor
  · rintro ⟨h1, e, he, hc⟩
    by_cases hi : i ≤ E.length
    · left
      rw [List.getElem?_append_left (by omega)] at he
      exact ⟨hi, h1, e, he, hc⟩
    · right
      rw [List.getElem?_append_right (by omega)] at he
      refine ⟨by omega, by omega, e, ?_, hc⟩
      rwa [show i - E.length - 1 = i - 1 - E.length by omega]
  · rintro (⟨hi, h1, e, he, hc⟩ | ⟨hi, h1, e, he, hc⟩)
    · refine ⟨h1, e, ?_, hc⟩
      rwa [List.getElem?_append_left (by omega)]
    · refine ⟨by omega, e, ?_, hc⟩
      rw [List.getElem?_append_right (by omega)]
      rwa [show i - 1 - E.length = i - E.length - 1 by omega]

/-- The winner of `E ++ F` lies in `F` whenever `F` covers `c`. -/
theorem winner_append_of_coe {E F : Body V} {P : Scope} {c : QBar} {w : ℕ}
    (h : winner F P c = w) : winner (E ++ F) P c = ↑(E.length + w) := by
  obtain ⟨hw, hmax⟩ := winner_eq_coe.1 h
  refine winner_eq_coe.2 ⟨covers_append.2 (Or.inr ⟨by have := hw.1; omega, by simpa using hw⟩),
    fun j hj => ?_⟩
  rcases covers_append.1 hj with ⟨hj, -⟩ | ⟨hj1, hj2⟩
  · omega
  · have := hmax _ hj2
    omega

/-- Where `F` does not cover `c`, the winner of `E ++ F` is the winner of `E`. -/
theorem winner_append_of_bot {E F : Body V} {P : Scope} {c : QBar}
    (h : winner F P c = ⊥) : winner (E ++ F) P c = winner E P c := by
  have hF := winner_eq_bot.1 h
  have key : ∀ i, Covers (E ++ F) P c i ↔ Covers E P c i := by
    intro i
    rw [covers_append]
    constructor
    · rintro (⟨-, h⟩ | ⟨-, h⟩)
      · exact h
      · exact absurd h (hF _)
    · intro hi
      exact Or.inl ⟨hi.le_length, hi⟩
  rcases winner_cases E P c with hE | ⟨w, hw⟩
  · rw [hE, winner_eq_bot]
    intro i hi
    exact winner_eq_bot.1 hE i ((key i).1 hi)
  · rw [hw, winner_eq_coe]
    obtain ⟨hw1, hw2⟩ := winner_eq_coe.1 hw
    exact ⟨(key w).2 hw1, fun j hj => hw2 j ((key j).1 hj)⟩

theorem winner_singleton {e : Scope × V} {P : Scope} {c : QBar} :
    winner [e] P c = if c ∈ e.1 ∧ c ∈ P then ((1 : ℕ) : WithBot ℕ) else ⊥ := by
  split_ifs with h
  · refine winner_eq_coe.2 ⟨⟨le_rfl, e, rfl, h⟩, fun j hj => hj.le_length⟩
  · refine winner_eq_bot.2 fun i hi => ?_
    have hl := hi.le_length
    obtain ⟨h1, e', he', hc⟩ := hi
    have hi1 : i = 1 := by simp at hl; omega
    subst hi1
    simp at he'
    subst he'
    exact h hc

/-! ### Covering entries

`SameAt c E E'` says that `E` and `E'` have the same entries covering `c`, in the
same order. Such bodies choose the same entry at `c`, and the prefixes before their
winners again have the same covering entries. -/

/-- The entries of `E` whose scope contains `c`, in order. -/
def covering (c : QBar) (E : Body V) : Body V := E.filter fun e => decide (c ∈ e.1)

/-- `E` and `E'` have the same covering entries at `c`, in the same order. -/
def SameAt (c : QBar) (E E' : Body V) : Prop := covering c E = covering c E'

theorem covering_append (c : QBar) (E F : Body V) :
    covering c (E ++ F) = covering c E ++ covering c F := List.filter_append _ _

theorem winner_covering {E : Body V} {P : Scope} {c : QBar} (hP : c ∈ P) :
    (winner E P c = ⊥ ↔ covering c E = []) ∧
    ∀ w : ℕ, winner E P c = w →
      ∃ e, E[w - 1]? = some e ∧ covering c E = covering c (E.take (w - 1)) ++ [e] := by
  induction E using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [covering, winner_eq_bot, Covers], fun w hw => ?_⟩
    have := (winner_entry hw).2.1
    have := (winner_entry hw).1
    simp at *
    omega
  | append_singleton E e ih =>
    by_cases he : c ∈ e.1
    · have hw : winner [e] P c = ((1 : ℕ) : WithBot ℕ) := by
        rw [winner_singleton, ite_eq_left ⟨he, hP⟩]
      have hwin := winner_append_of_coe (E := E) hw
      refine ⟨?_, fun w h => ?_⟩
      · simp [hwin, covering, he]
      · rw [hwin] at h
        have h' : w = E.length + 1 := (WithBot.coe_inj.1 h).symm
        subst h'
        refine ⟨e, by simp, ?_⟩
        simp [covering, List.filter_append, he]
    · have hw : winner [e] P c = ⊥ := by
        rw [winner_singleton, ite_eq_right (fun h => he h.1)]
      have hwin := winner_append_of_bot (E := E) hw
      have hcov : covering c (E ++ [e]) = covering c E := by
        simp [covering, List.filter_append, he]
      refine ⟨by rw [hwin, hcov]; exact ih.1, fun w h => ?_⟩
      rw [hwin] at h
      obtain ⟨e', he', hcov'⟩ := ih.2 w h
      have hle := (winner_entry h).2.1
      have h1 := (winner_entry h).1
      refine ⟨e', ?_, ?_⟩
      · rwa [List.getElem?_append_left (by omega)]
      · rw [hcov, hcov', List.take_append_of_le_length (by omega)]

/-- Bodies with the same covering entries at `c` choose the same entry at `c`, and the
prefixes before the two winners again have the same covering entries. -/
theorem SameAt.winner {E E' : Body V} {P : Scope} {c : QBar} (h : SameAt c E E') :
    (winner E P c = ⊥ ↔ winner E' P c = ⊥) ∧
    ∀ w : ℕ, winner E P c = w → ∃ w' : ℕ, winner E' P c = w' ∧ E'[w' - 1]? = E[w - 1]? ∧
      SameAt c (E.take (w - 1)) (E'.take (w' - 1)) := by
  by_cases hP : c ∈ P
  · have h1 := winner_covering (E := E) hP
    have h2 := winner_covering (E := E') hP
    refine ⟨by rw [h1.1, h2.1, h], fun w hw => ?_⟩
    obtain ⟨e, he, hc⟩ := h1.2 w hw
    rcases winner_cases E' P c with h' | ⟨w', hw'⟩
    · rw [h2.1, ← h, hc] at h'
      simp at h'
    · obtain ⟨e', he', hc'⟩ := h2.2 w' hw'
      rw [SameAt, hc, hc'] at h
      obtain ⟨h3, h4⟩ := List.append_inj' h rfl
      simp at h4
      subst h4
      exact ⟨w', hw', by rw [he, he'], h3⟩
  · refine ⟨by simp [winner_of_not_mem hP], fun w hw => ?_⟩
    rw [winner_of_not_mem hP] at hw
    exact absurd hw WithBot.bot_ne_coe

theorem SameAt.refl (c : QBar) (E : Body V) : SameAt c E E := rfl

theorem SameAt.symm {c : QBar} {E E' : Body V} (h : SameAt c E E') : SameAt c E' E := Eq.symm h

/-- The entry chosen at `c` by the `n`-th nested same-coordinate read: `n = 0` is the read
itself, and each further read sees only the prefix before the previous winner. -/
noncomputable def nestedEntry (P : Scope) (c : QBar) : ℕ → Body V → Option (Scope × V)
  | 0, E => match winner E P c with
    | none => none
    | some w => E[w - 1]?
  | n + 1, E => match winner E P c with
    | none => none
    | some w => nestedEntry P c n (E.take (w - 1))

/-- Bodies with the same covering entries at `c` choose the same entry at every depth of
same-coordinate reads. -/
theorem SameAt.nestedEntry {P : Scope} {c : QBar} :
    ∀ (n : ℕ) {E E' : Body V}, (c ∈ P → SameAt c E E') →
      Isn.nestedEntry P c n E = Isn.nestedEntry P c n E' := by
  intro n
  induction n with
  | zero =>
    intro E E' h
    by_cases hP : c ∈ P
    · have hw := (h hP).winner (P := P)
      rcases winner_cases E P c with h0 | ⟨w, hw0⟩
      · simp only [Isn.nestedEntry, h0, hw.1.1 h0]
      · obtain ⟨w', hw', he, -⟩ := hw.2 w hw0
        simp only [Isn.nestedEntry]
        rw [hw0, hw']
        exact he.symm
    · simp only [Isn.nestedEntry, winner_of_not_mem hP]
  | succ n ih =>
    intro E E' h
    by_cases hP : c ∈ P
    · have hw := (h hP).winner (P := P)
      rcases winner_cases E P c with h0 | ⟨w, hw0⟩
      · simp only [Isn.nestedEntry, h0, hw.1.1 h0]
      · obtain ⟨w', hw', -, hpre⟩ := hw.2 w hw0
        simp only [Isn.nestedEntry]
        rw [hw0, hw']
        exact ih fun _ => hpre
    · simp only [Isn.nestedEntry, winner_of_not_mem hP]

theorem winner_nil (P : Scope) (c : QBar) : winner ([] : Body V) P c = ⊥ :=
  winner_eq_bot.2 fun _ hi => absurd hi.le_length (by have := hi.1; simp only [List.length_nil]; omega)

/-- The winner of `e :: E`: one place later than the winner of `E`, or `e` itself. -/
theorem winner_cons (e : Scope × V) (E : Body V) (P : Scope) (c : QBar) :
    winner (e :: E) P c =
      match winner E P c with
      | some w => some (w + 1)
      | none => if c ∈ e.1 ∧ c ∈ P then some 1 else none := by
  rcases winner_cases E P c with h | ⟨w, h⟩
  · rw [show e :: E = [e] ++ E from rfl, winner_append_of_bot h, h, winner_singleton]
    rfl
  · rw [show e :: E = [e] ++ E from rfl, winner_append_of_coe h, h, List.length_singleton,
      Nat.add_comm]
    rfl

/-- A computable winner, for concrete bodies. -/
def winnerL (P : Scope) (c : QBar) : Body V → Option ℕ
  | [] => none
  | e :: E => match winnerL P c E with
    | some w => some (w + 1)
    | none => if c ∈ e.1 ∧ c ∈ P then some 1 else none

theorem winner_eq_winnerL (E : Body V) (P : Scope) (c : QBar) : winner E P c = winnerL P c E := by
  induction E with
  | nil => exact winner_nil P c
  | cons e E ih => rw [winner_cons, ih]; rfl

/-- The winner sees the parent only through whether it contains `c`. -/
theorem winner_congr_P {E : Body V} {P P' : Scope} {c : QBar} (h : c ∈ P ↔ c ∈ P') :
    winner E P c = winner E P' c := by
  have hc : ∀ i, Covers E P c i ↔ Covers E P' c i := fun i => by simp only [Covers, h]
  rcases winner_cases E P c with h0 | ⟨w, hw⟩
  · rw [h0, eq_comm, winner_eq_bot]
    exact fun i hi => winner_eq_bot.1 h0 i ((hc i).2 hi)
  · rw [hw, eq_comm, winner_eq_coe]
    obtain ⟨h1, h2⟩ := winner_eq_coe.1 hw
    exact ⟨(hc w).1 h1, fun j hj => h2 j ((hc j).2 hj)⟩

end Winner

/-! ## Blocks

A block is a list of children, each a key with a scope and a value. `F_k` lists, in
entry order, every scope `T` of the child `k` in each `v_i`, flattened to
`T ∩ S_i ∩ P` with its value. -/

/-- A block: its children in order, each a key, a scope and a value. -/
abbrev Block (K W : Type*) := List (K × Scope × W)

section Blocks

variable {K W : Type*} [DecidableEq K]

/-- The segment that one entry `(S_i, v_i)` contributes to `F_k`. -/
def segment (P : Scope) (k : K) (e : Scope × Block K W) : Body W :=
  (e.2.filter fun x => x.1 = k).map fun x => (x.2.1.inter (e.1.inter P), x.2.2)

/-- `F_k`: the flattened body of the key `k`. -/
def flat (E : Body (Block K W)) (P : Scope) (k : K) : Body W := E.flatMap (segment P k)

open Classical in
/-- The block reading at `c`: no value without a winner; otherwise the map from each key
`k` whose `F_k` has a winner at `c` to its reading `R (F_k) P c`. The reading of a flat
body is a parameter. -/
noncomputable def blockRead {X : Type*} (R : Body W → Scope → QBar → X)
    (E : Body (Block K W)) (P : Scope) (c : QBar) : Option (K → Option X) :=
  if winner E P c = ⊥ then none
  else some fun k => if winner (flat E P k) P c = ⊥ then none else some (R (flat E P k) P c)

theorem flat_append (E F : Body (Block K W)) (P : Scope) (k : K) :
    flat (E ++ F) P k = flat E P k ++ flat F P k := List.flatMap_append

theorem mem_segment {P : Scope} {k : K} {e : Scope × Block K W} {x : Scope × W} :
    x ∈ segment P k e ↔ ∃ T, (k, T, x.2) ∈ e.2 ∧ x.1 = T.inter (e.1.inter P) := by
  unfold segment
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨k', T, u⟩, ⟨hm, rfl⟩, rfl⟩
    exact ⟨T, hm, rfl⟩
  · rintro ⟨T, hm, hx⟩
    exact ⟨(k, T, x.2), ⟨hm, rfl⟩, Prod.ext hx.symm rfl⟩

theorem mem_flat {E : Body (Block K W)} {P : Scope} {k : K} {x : Scope × W} :
    x ∈ flat E P k ↔ ∃ e ∈ E, ∃ T, (k, T, x.2) ∈ e.2 ∧ x.1 = T.inter (e.1.inter P) := by
  unfold flat
  simp only [List.mem_flatMap, mem_segment]

end Blocks

/-! ## Plain values and readings -/

/-- Stream names. -/
abbrev Name := String

/-- A reading: a number, no value, or an error. -/
inductive Res where
  | num (x : QBar)
  | noval
  | err
  deriving DecidableEq

namespace Res

/-- Lift a binary operation on coordinates; arithmetic on no value is an error (VII.D). -/
def lift2 (f : QBar → QBar → Option QBar) : Res → Res → Res
  | num x, num y => match f x y with
    | some z => num z
    | none => err
  | _, _ => err

/-- `+` on readings. -/
def add : Res → Res → Res := lift2 QBar.add
/-- `-` on readings. -/
def sub : Res → Res → Res := lift2 QBar.sub
/-- `·` on readings. -/
def mul : Res → Res → Res := lift2 QBar.mul

/-- A finite number. -/
abbrev q (x : ℚ) : Res := num (QBar.ofRat x)

@[simp] theorem add_q (x y : ℚ) : add (q x) (q y) = q (x + y) := rfl
@[simp] theorem sub_q (x y : ℚ) : sub (q x) (q y) = q (x - y) := by
  simp [sub, lift2]
@[simp] theorem mul_q (x y : ℚ) : mul (q x) (q y) = q (x * y) := rfl

end Res

/-- A plain value. `read s e` reads the stream `s`, which has no inputs, at the coordinate
`e`, as in `total(t - 1ₜ)`. `call s as` calls the stream `s` with the inputs `as` at the
current coordinate, as in `x(aₜ + 1ₜ)`; the anchor is an ordinary input. -/
inductive Expr where
  | lit (r : Res)
  | coord
  | progress
  | op (f : List Res → Res) (args : List Expr)
  | read (s : Name) (pos : Expr)
  | call (s : Name) (args : List Expr)

/-- A request made while evaluating a value: a stream, its inputs, a coordinate, and whether
it is a call with inputs, which passes the caller's clipped scope down. -/
structure Req where
  s : Name
  args : List Res
  c : QBar
  inherit : Bool
  deriving DecidableEq

/-- The evaluation frame of a winning entry: the stream, its inputs, the coordinate, the
winning index, and the clipped scope `S_w ∩ P`. -/
structure Frame where
  s : Name
  args : List Res
  c : QBar
  w : ℕ
  clip : Scope

/-- `progress` (II.F): `(c − lo)/(hi − lo)` over the clipped scope; an error when an end is
infinite or the scope is a point. -/
def progressAt (clip : Scope) (c : QBar) : Res :=
  match clip.lo, clip.hi, c with
  | some (some l), some (some h), some (some x) =>
    if l = h then .err else .q ((x - l) / (h - l))
  | _, _, _ => .err

theorem progressAt_ofRat {l h : ℚ} (x : ℚ) (hlh : l ≠ h) :
    progressAt ⟨QBar.ofRat l, QBar.ofRat h⟩ (QBar.ofRat x) = .q ((x - l) / (h - l)) :=
  show (if l = h then Res.err else Res.q ((x - l) / (h - l))) = _ from ite_eq_right hlh

mutual
/-- The value of an expression in a frame, given the readings `o` of its requests. -/
def evalE (o : Req → Res) (fr : Frame) : Expr → Res
  | .lit r => r
  | .coord => .num fr.c
  | .progress => progressAt fr.clip fr.c
  | .op f as => f (evalL o fr as)
  | .read s e =>
    match evalE o fr e with
    | .num c' => o ⟨s, [], c', false⟩
    | .noval => .noval
    | .err => .err
  | .call s as => if Res.err ∈ evalL o fr as then .err else o ⟨s, evalL o fr as, fr.c, true⟩
/-- The values of a list of expressions. -/
def evalL (o : Req → Res) (fr : Frame) : List Expr → List Res
  | [] => []
  | e :: es => evalE o fr e :: evalL o fr es
end

mutual
/-- The requests an expression makes in a frame, given the readings `o`. -/
def reqsE (o : Req → Res) (fr : Frame) : Expr → List Req
  | .lit _ => []
  | .coord => []
  | .progress => []
  | .op _ as => reqsL o fr as
  | .read s e =>
    reqsE o fr e ++
      match evalE o fr e with
      | .num c' => [⟨s, [], c', false⟩]
      | _ => []
  | .call s as =>
    reqsL o fr as ++ if Res.err ∈ evalL o fr as then [] else [⟨s, evalL o fr as, fr.c, true⟩]
/-- The requests of a list of expressions. -/
def reqsL (o : Req → Res) (fr : Frame) : List Expr → List Req
  | [] => []
  | e :: es => reqsE o fr e ++ reqsL o fr es
end

/-- A program: the body of each stream for each list of input readings. -/
abbrev Prog := Name → List Res → Body Expr

/-- A read: a stream with its inputs, a coordinate, a parent span, and how many entries it
may see (`none` for all of them). -/
structure Query where
  s : Name
  args : List Res
  c : QBar
  P : Scope
  upto : Option ℕ

/-- A read of the same stream with the same inputs at the same coordinate is a
same-coordinate read: it sees only the entries before the winner, `upto = w − 1`. -/
def Frame.query (fr : Frame) (rq : Req) : Query where
  s := rq.s
  args := rq.args
  c := rq.c
  P := if rq.inherit then fr.clip else Scope.line
  upto := if rq.s = fr.s ∧ rq.args = fr.args ∧ rq.c = fr.c then some (fr.w - 1) else none

/-- Whether a request from `fr` is a same-coordinate read of its own stream. -/
def Frame.IsSame (fr : Frame) (rq : Req) : Prop := rq.s = fr.s ∧ rq.args = fr.args ∧ rq.c = fr.c

/-- The entries a read may see. -/
def Query.body (p : Prog) (q : Query) : Body Expr :=
  match q.upto with
  | none => p q.s q.args
  | some n => (p q.s q.args).take n

/-- The frame of entry `w`, with scope `S`, of the read `q`. -/
def Query.frame (q : Query) (w : ℕ) (S : Scope) : Frame := ⟨q.s, q.args, q.c, w, S.inter q.P⟩

/-- A top-level read of `s` with inputs `args` at `c`: parent the whole line, every entry
visible. -/
def Query.top (s : Name) (args : List Res) (c : QBar) : Query := ⟨s, args, c, Scope.line, none⟩

/-- `Read p G q r`: the read `q` finishes with reading `r`. No winner gives no value;
otherwise the winning value is evaluated at `c`, every read it makes finishes, and each
of those reads satisfies the guard `G`. With `G = ⊤` this is the semantics of VIII.A; the
guard expresses side conditions such as "no read of the stream inside `O`". -/
inductive Read (p : Prog) (G : Query → Prop) : Query → Res → Prop
  | gap {q : Query} : winner (q.body p) q.P q.c = ⊥ → Read p G q .noval
  | win {q : Query} {w : ℕ} {S : Scope} {v : Expr} (o : Req → Res)
      (hw : winner (q.body p) q.P q.c = w) (hv : (q.body p)[w - 1]? = some (S, v))
      (hG : ∀ rq ∈ reqsE o (q.frame w S) v, G ((q.frame w S).query rq))
      (hr : ∀ rq ∈ reqsE o (q.frame w S) v, Read p G ((q.frame w S).query rq) (o rq)) :
      Read p G q (evalE o (q.frame w S) v)

/-- The plain semantics: no guard. -/
abbrev Reads (p : Prog) : Query → Res → Prop := Read p fun _ => True

/-! ### Basic facts about evaluation -/

mutual
/-- If two oracles agree on every request both of them lead to, the value and the
requests are the same. -/
theorem evalE_agree (fr : Frame) : ∀ (e : Expr) (o o' : Req → Res),
    (∀ rq ∈ reqsE o fr e, rq ∈ reqsE o' fr e → o rq = o' rq) →
    evalE o fr e = evalE o' fr e ∧ reqsE o fr e = reqsE o' fr e
  | .lit _, _, _, _ => by simp [evalE, reqsE]
  | .coord, _, _, _ => by simp [evalE, reqsE]
  | .progress, _, _, _ => by simp [evalE, reqsE]
  | .op f as, o, o', h => by
    have := evalL_agree fr as o o' (by simpa [reqsE] using h)
    simp [evalE, reqsE, this.1, this.2]
  | .read s e, o, o', h => by
    have ih := evalE_agree fr e o o' fun rq h1 h2 =>
      h rq (by simp [reqsE, h1]) (by simp [reqsE, h2])
    simp only [evalE, reqsE, ih.1, ih.2, and_true]
    split
    · rename_i c' hc
      apply h
      · simp [reqsE, ih.1, hc]
      · simp [reqsE, hc]
    · rfl
    · rfl
  | .call s as, o, o', h => by
    have ih := evalL_agree fr as o o' fun rq h1 h2 =>
      h rq (by simp [reqsE, h1]) (by simp [reqsE, h2])
    simp only [evalE, reqsE, ih.1, ih.2, and_true]
    split
    · rfl
    · apply h
      · simp [reqsE, ih.1, *]
      · simp [reqsE, *]
/-- `evalE_agree` for lists. -/
theorem evalL_agree (fr : Frame) : ∀ (es : List Expr) (o o' : Req → Res),
    (∀ rq ∈ reqsL o fr es, rq ∈ reqsL o' fr es → o rq = o' rq) →
    evalL o fr es = evalL o' fr es ∧ reqsL o fr es = reqsL o' fr es
  | [], _, _, _ => by simp [evalL, reqsL]
  | e :: es, o, o', h => by
    have ih1 := evalE_agree fr e o o' fun rq h1 h2 =>
      h rq (by simp [reqsL, h1]) (by simp [reqsL, h2])
    have ih2 := evalL_agree fr es o o' fun rq h1 h2 =>
      h rq (by simp [reqsL, h1]) (by simp [reqsL, h2])
    simp [evalL, reqsL, ih1.1, ih1.2, ih2.1, ih2.2]
end

mutual
/-- Evaluation sees the frame only through its coordinate and its clipped scope. -/
theorem evalE_frame {fr fr' : Frame} (hc : fr.c = fr'.c) (hclip : fr.clip = fr'.clip) :
    ∀ (e : Expr) (o : Req → Res), evalE o fr e = evalE o fr' e ∧ reqsE o fr e = reqsE o fr' e
  | .lit _, _ => by simp [evalE, reqsE]
  | .coord, _ => by simp [evalE, reqsE, hc]
  | .progress, _ => by simp [evalE, reqsE, hc, hclip]
  | .op f as, o => by
    have := evalL_frame hc hclip as o
    simp [evalE, reqsE, this.1, this.2]
  | .read s e, o => by
    have := evalE_frame hc hclip e o
    simp [evalE, reqsE, this.1, this.2]
  | .call s as, o => by
    have := evalL_frame hc hclip as o
    simp [evalE, reqsE, this.1, this.2, hc]
/-- `evalE_frame` for lists. -/
theorem evalL_frame {fr fr' : Frame} (hc : fr.c = fr'.c) (hclip : fr.clip = fr'.clip) :
    ∀ (es : List Expr) (o : Req → Res), evalL o fr es = evalL o fr' es ∧ reqsL o fr es = reqsL o fr' es
  | [], _ => by simp [evalL, reqsL]
  | e :: es, o => by
    have h1 := evalE_frame hc hclip e o
    have h2 := evalL_frame hc hclip es o
    simp [evalL, reqsL, h1.1, h1.2, h2.1, h2.2]
end

/-- A guard can be weakened. -/
theorem Read.mono {p : Prog} {G G' : Query → Prop} (hG : ∀ q, G q → G' q) :
    ∀ {q r}, Read p G q r → Read p G' q r := by
  intro q r h
  induction h with
  | gap h => exact .gap h
  | win o hw hv hg _ ih => exact .win o hw hv (fun rq h => hG _ (hg rq h)) ih

/-! ### Simulation

Readings of two programs agree when every pair of related reads chooses entries with the
same value, evaluated in frames that the value cannot tell apart, and leads to related reads
below. Sections C, E and F are instances. -/

/-- The general simulation. -/
theorem Read.sim {p p' : Prog} {G : Query → Prop} (Rq : Query → Query → Prop)
    (hgap : ∀ q q', Rq q q' → winner (q.body p) q.P q.c = ⊥ → winner (q'.body p') q'.P q'.c = ⊥)
    (hwin : ∀ q q' (w : ℕ) S v (o : Req → Res), Rq q q' → winner (q.body p) q.P q.c = w →
      (q.body p)[w - 1]? = some (S, v) →
      (∀ rq ∈ reqsE o (q.frame w S) v, G ((q.frame w S).query rq)) →
      ∃ (w' : ℕ) (S' : Scope), winner (q'.body p') q'.P q'.c = w' ∧
        (q'.body p')[w' - 1]? = some (S', v) ∧
        evalE o (q'.frame w' S') v = evalE o (q.frame w S) v ∧
        reqsE o (q'.frame w' S') v = reqsE o (q.frame w S) v ∧
        ∀ rq ∈ reqsE o (q.frame w S) v,
          G ((q'.frame w' S').query rq) ∧ Rq ((q.frame w S).query rq) ((q'.frame w' S').query rq)) :
    ∀ {q r}, Read p G q r → ∀ {q'}, Rq q q' → Read p' G q' r := by
  intro q r h
  induction h with
  | gap h => intro q' hq; exact .gap (hgap _ _ hq h)
  | @win q w S v o hw hv hG _ ih =>
    intro q' hq
    obtain ⟨w', S', hw', hv', he, hrq, hrel⟩ := hwin q q' w S v o hq hw hv hG
    rw [← he]
    refine .win o hw' hv' ?_ ?_
    · intro rq hm
      rw [hrq] at hm
      exact (hrel rq hm).1
    · intro rq hm
      rw [hrq] at hm
      exact ih rq hm (hrel rq hm).2

/-- Two reads that differ at most in their visible bodies, which have the same covering
entries. -/
def Corr (p p' : Prog) (q q' : Query) : Prop :=
  q'.s = q.s ∧ q'.args = q.args ∧ q'.c = q.c ∧ q'.P = q.P ∧
    (q.c ∈ q.P → SameAt q.c (q.body p) (q'.body p'))

theorem Query.body_take {p : Prog} {q : Query} {w : ℕ} (hw : w ≤ (q.body p).length) :
    (q.body p).take (w - 1) = (p q.s q.args).take (w - 1) := by
  unfold Query.body at *
  split at hw
  · simp_all
  · rename_i n hn
    simp only [List.length_take] at hw ⊢
    rw [List.take_take]
    congr 1
    omega

theorem Frame.query_body_same {p : Prog} {fr : Frame} {rq : Req} (h : fr.IsSame rq) :
    (fr.query rq).body p = (p fr.s fr.args).take (fr.w - 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp [Frame.query, Query.body, h1, h2, h3]

theorem Frame.query_body_other {p : Prog} {fr : Frame} {rq : Req} (h : ¬ fr.IsSame rq) :
    (fr.query rq).body p = p rq.s rq.args := by
  unfold Frame.IsSame at h
  simp [Frame.query, Query.body, h]

/-- The simulation for bodies with the same covering entries. The guard `G` may depend only
on the stream, inputs, coordinate and parent of a read, and must give the same covering
entries in the two programs for every full read it allows. -/
theorem Read.sim_sameAt {p p' : Prog} {G : Query → Prop}
    (hGq : ∀ q q' : Query, q'.s = q.s → q'.args = q.args → q'.c = q.c → q'.P = q.P → G q → G q')
    (hG : ∀ q, G q → q.upto = none → q.c ∈ q.P → SameAt q.c (p q.s q.args) (p' q.s q.args)) :
    ∀ {q r}, Read p G q r → ∀ {q'}, Corr p p' q q' → Read p' G q' r := by
  refine Read.sim (Corr p p') ?_ ?_
  · rintro q q' ⟨hs, ha, hc, hP, hS⟩ h
    by_cases hm : q.c ∈ q.P
    · rw [hc, hP]
      exact ((hS hm).winner (P := q.P)).1.1 h
    · rw [hc, hP]
      exact winner_of_not_mem hm
  · rintro q q' w S v o ⟨hs, ha, hc, hP, hS⟩ hw hv hgd
    have hm : q.c ∈ q.P := winner_mem hw
    obtain ⟨w', hw', he, hpre⟩ := ((hS hm).winner (P := q.P)).2 w hw
    have hfr : (q'.frame w' S).c = (q.frame w S).c ∧ (q'.frame w' S).clip = (q.frame w S).clip := by
      simp [Query.frame, hc, hP]
    have hev := fun e => evalE_frame hfr.1 hfr.2 e o
    refine ⟨w', S, by rw [hc, hP]; exact hw', by rw [he, hv], (hev v).1, (hev v).2, ?_⟩
    intro rq hrq
    have hq1 : ((q'.frame w' S).query rq).s = ((q.frame w S).query rq).s := rfl
    have hq2 : ((q'.frame w' S).query rq).args = ((q.frame w S).query rq).args := rfl
    have hq3 : ((q'.frame w' S).query rq).c = ((q.frame w S).query rq).c := rfl
    have hq4 : ((q'.frame w' S).query rq).P = ((q.frame w S).query rq).P := by
      simp [Frame.query, Query.frame, hP]
    refine ⟨hGq _ _ hq1 hq2 hq3 hq4 (hgd rq hrq), hq1, hq2, hq3, hq4, fun hm' => ?_⟩
    have hsame : (q.frame w S).IsSame rq ↔ (q'.frame w' S).IsSame rq := by
      simp [Frame.IsSame, Query.frame, hs, ha, hc]
    by_cases h : (q.frame w S).IsSame rq
    · have hc' : ((q.frame w S).query rq).c = q.c := by
        obtain ⟨-, -, h3⟩ := h
        exact h3
      rw [Frame.query_body_same h, Frame.query_body_same (hsame.1 h), hc']
      have hl := (winner_entry hw).2.1
      have hl' := (winner_entry hw').2.1
      simp only [Query.frame]
      rw [← Query.body_take hl, ← Query.body_take hl']
      exact hpre
    · rw [Frame.query_body_other h, Frame.query_body_other (fun h' => h (hsame.2 h'))]
      exact hG _ (hgd rq hrq) (by simp only [Frame.query]; exact ite_eq_right h) hm'

/-- A guard that depends only on the stream, inputs, coordinate and parent of a read. -/
def GuardOK (G : Query → Prop) : Prop :=
  ∀ q q' : Query, q'.s = q.s → q'.args = q.args → q'.c = q.c → q'.P = q.P → G q → G q'

/-- A full read corresponds to itself in a program with the same covering entries. -/
theorem corr_top {p p' : Prog} {q : Query} (hup : q.upto = none)
    (h : q.c ∈ q.P → SameAt q.c (p q.s q.args) (p' q.s q.args)) : Corr p p' q q := by
  refine ⟨rfl, rfl, rfl, rfl, fun hm => ?_⟩
  simp only [Query.body, hup]
  exact h hm

/-- `Read.win` with the reading given. -/
theorem Read.win' {p : Prog} {G : Query → Prop} {q : Query} {w : ℕ} {S : Scope} {v : Expr}
    (o : Req → Res) (hw : winner (q.body p) q.P q.c = w) (hv : (q.body p)[w - 1]? = some (S, v))
    (hG : ∀ rq ∈ reqsE o (q.frame w S) v, G ((q.frame w S).query rq))
    (hr : ∀ rq ∈ reqsE o (q.frame w S) v, Read p G ((q.frame w S).query rq) (o rq)) {r : Res}
    (he : evalE o (q.frame w S) v = r) : Read p G q r :=
  he ▸ Read.win o hw hv hG hr

/-- `Read.win'` for the plain semantics. -/
theorem Reads.win {p : Prog} {q : Query} {w : ℕ} {S : Scope} {v : Expr} (o : Req → Res)
    (hw : winner (q.body p) q.P q.c = w) (hv : (q.body p)[w - 1]? = some (S, v))
    (hr : ∀ rq ∈ reqsE o (q.frame w S) v, Reads p ((q.frame w S).query rq) (o rq)) {r : Res}
    (he : evalE o (q.frame w S) v = r) : Reads p q r :=
  Read.win' o hw hv (fun _ _ => trivial) hr he

/-- Every entry a read may see is an entry of the stream's body. -/
theorem Query.mem_body {p : Prog} {q : Query} {e : Scope × Expr} (h : e ∈ q.body p) :
    e ∈ p q.s q.args := by
  unfold Query.body at h
  split at h
  · exact h
  · exact List.mem_of_mem_take h

end Isn
