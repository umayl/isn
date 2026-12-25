import IsnProofs.Defs
import Mathlib.Tactic.Ring

/-!
# VIII.J. Static checks are exact

**Claim.** Suppose that, after clipping, a stream's scope endpoints are either all constants,
or all the same anchor plus constants; `±∞` may appear in either case. Then never-wins, gaps
and overlaps are decided exactly for every finite anchor at once, in `O(n log n)` time per key.

This file proves the mathematics behind the claim.

* Moving the anchor from `α` to `β` moves every coordinate by the order isomorphism `shift`.
  So the winner, and every check (never-wins, gaps, missing sinks and overlaps), is the same
  for every finite anchor (`winner_anchor`, `checks_anchor`).
* Clipping keeps every endpoint in the same form (`EScope.eval_inter`).
* The distinct endpoints cut the axis into at most `4n + 1` pieces. Each piece is an interval,
  and the set of covering entries is constant on it (`pieces`).

The sorting and the heap sweep, with their `O(n log n)` bound, are not mechanised.
-/

namespace Isn

/-! ## Endpoints in one form -/

/-- A scope endpoint after clipping: `−∞`, `+∞`, or a constant `x`. In an anchored stream
a constant endpoint means `α + x` for the anchor `α`. -/
inductive End where
  | negInf
  | posInf
  | fin (x : ℚ)

/-- The coordinate of an endpoint. If `anch`, every finite endpoint is the anchor `α` plus its
constant; otherwise the anchor is not used. -/
def End.eval (anch : Bool) (α : ℚ) : End → QBar
  | .negInf => ⊥
  | .posInf => ⊤
  | .fin x => QBar.ofRat (if anch then α + x else x)

/-- A scope whose two endpoints are in that form. -/
structure EScope where
  lo : End
  hi : End

def EScope.eval (anch : Bool) (α : ℚ) (S : EScope) : Scope := ⟨S.lo.eval anch α, S.hi.eval anch α⟩

/-- A body whose scopes are all in the same form. -/
abbrev EBody (V : Type*) := List (EScope × V)

def EBody.eval {V : Type*} (anch : Bool) (α : ℚ) (B : EBody V) : Body V :=
  B.map fun e => (e.1.eval anch α, e.2)

/-! ## Moving the anchor -/

/-- Moving every finite coordinate by `d`, keeping `±∞` fixed. -/
def shift (d : ℚ) (a : QBar) : QBar := WithBot.map (WithTop.map (· + d)) a

theorem shift_le_shift (d : ℚ) {a b : QBar} : shift d a ≤ shift d b ↔ a ≤ b :=
  WithBot.map_le_map_iff _ (WithTop.map_le_map_iff _ (add_le_add_iff_right d))

theorem shift_lt_shift (d : ℚ) {a b : QBar} : shift d a < shift d b ↔ a < b := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, shift_le_shift, shift_le_shift]

theorem shift_top (d : ℚ) : shift d ⊤ = ⊤ := rfl

theorem shift_shift (d e : ℚ) (a : QBar) : shift d (shift e a) = shift (e + d) a := by
  rcases a with _ | _ | x
  · rfl
  · rfl
  · show QBar.ofRat (x + e + d) = QBar.ofRat (x + (e + d))
    rw [add_assoc]

theorem shift_zero (a : QBar) : shift 0 a = a := by
  rcases a with _ | _ | x
  · rfl
  · rfl
  · show QBar.ofRat (x + 0) = QBar.ofRat x
    rw [add_zero]

theorem shift_surjective (d : ℚ) : Function.Surjective (shift d) :=
  fun a => ⟨shift (-d) a, by rw [shift_shift, neg_add_cancel, shift_zero]⟩

/-- The step that takes anchor `α` to anchor `β`. -/
def step (anch : Bool) (α β : ℚ) : ℚ := if anch then β - α else 0

theorem End.eval_anchor (anch : Bool) (α β : ℚ) (e : End) :
    e.eval anch β = shift (step anch α β) (e.eval anch α) := by
  cases e with
  | negInf => rfl
  | posInf => rfl
  | fin x =>
    show QBar.ofRat _ = QBar.ofRat _
    cases anch
    · simp [step]
    · simp only [step, ite_true, QBar.ofRat_inj]
      ring

theorem EScope.mem_anchor (anch : Bool) (α β : ℚ) (S : EScope) (c : QBar) :
    shift (step anch α β) c ∈ S.eval anch β ↔ c ∈ S.eval anch α := by
  simp only [Scope.mem_def, EScope.eval, End.eval_anchor anch α β, shift_le_shift]

/-- Two bodies with the same covering entries at two coordinates have the same winner. -/
theorem winner_eq_of_covers {V V' : Type*} {E : Body V} {E' : Body V'} {P P' : Scope}
    {c c' : QBar} (h : ∀ i, Covers E P c i ↔ Covers E' P' c' i) :
    winner E P c = winner E' P' c' := by
  unfold winner
  congr 1
  ext i
  rw [mem_coverSet, mem_coverSet, h]

theorem covers_anchor {V : Type*} (anch : Bool) (α β : ℚ) (B : EBody V) (PS : EScope)
    (c : QBar) (i : ℕ) :
    Covers (B.eval anch β) (PS.eval anch β) (shift (step anch α β) c) i ↔
      Covers (B.eval anch α) (PS.eval anch α) c i := by
  unfold Covers EBody.eval
  simp only [List.getElem?_map, Option.map_eq_some_iff]
  constructor
  · rintro ⟨h1, -, ⟨e, he, rfl⟩, hc, hP⟩
    exact ⟨h1, _, ⟨e, he, rfl⟩, (EScope.mem_anchor anch α β e.1 c).1 hc,
      (EScope.mem_anchor anch α β PS c).1 hP⟩
  · rintro ⟨h1, -, ⟨e, he, rfl⟩, hc, hP⟩
    exact ⟨h1, _, ⟨e, he, rfl⟩, (EScope.mem_anchor anch α β e.1 c).2 hc,
      (EScope.mem_anchor anch α β PS c).2 hP⟩

/-- **The order does not depend on the anchor.** Moving the anchor from `α` to `β` moves the
winner with the coordinates. -/
theorem winner_anchor {V : Type*} (anch : Bool) (α β : ℚ) (B : EBody V) (PS : EScope)
    (c : QBar) :
    winner (B.eval anch β) (PS.eval anch β) (shift (step anch α β) c) =
      winner (B.eval anch α) (PS.eval anch α) c :=
  winner_eq_of_covers fun i => covers_anchor anch α β B PS c i

/-! ## The checks -/

section Checks

variable {V : Type*}

/-- Entry `i` never wins. -/
def NeverWins (E : Body V) (P : Scope) (i : ℕ) : Prop := ∀ c, winner E P c ≠ ↑i

/-- A gap: an uncovered coordinate between covered ones. -/
def HasGap (E : Body V) (P : Scope) : Prop :=
  ∃ a c b, a < c ∧ c < b ∧ winner E P a ≠ ⊥ ∧ winner E P c = ⊥ ∧ winner E P b ≠ ⊥

/-- A missing sink: some coordinate is covered, but `+∞` is not. -/
def MissingSink (E : Body V) (P : Scope) : Prop :=
  (∃ c, winner E P c ≠ ⊥) ∧ winner E P ⊤ = ⊥

/-- An overlap: a coordinate covered by two entries. -/
def HasOverlap (E : Body V) (P : Scope) : Prop :=
  ∃ c i j, i ≠ j ∧ Covers E P c i ∧ Covers E P c j

end Checks

/-- The checks are the same for two bodies related by an order isomorphism of `ℚ̄` that fixes
`+∞` and carries the covering entries. -/
theorem checks_transfer {V V' : Type*} {E : Body V} {E' : Body V'} {P P' : Scope}
    (τ : QBar → QBar) (hle : ∀ {a b}, τ a ≤ τ b ↔ a ≤ b) (hs : Function.Surjective τ)
    (ht : τ ⊤ = ⊤) (hc : ∀ c i, Covers E' P' (τ c) i ↔ Covers E P c i) :
    (∀ i, NeverWins E' P' i ↔ NeverWins E P i) ∧ (HasGap E' P' ↔ HasGap E P) ∧
      (MissingSink E' P' ↔ MissingSink E P) ∧ (HasOverlap E' P' ↔ HasOverlap E P) := by
  have hw : ∀ c, winner E' P' (τ c) = winner E P c := fun c => winner_eq_of_covers (hc c)
  have hlt : ∀ {a b}, τ a < τ b ↔ a < b := by
    intro a b
    rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hle, hle]
  refine ⟨fun i => ⟨fun h c => ?_, fun h c => ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← hw]
    exact h _
  · obtain ⟨c, rfl⟩ := hs c
    rw [hw]
    exact h c
  · rintro ⟨a, c, b, h1, h2, ha, hc', hb⟩
    obtain ⟨a, rfl⟩ := hs a
    obtain ⟨c, rfl⟩ := hs c
    obtain ⟨b, rfl⟩ := hs b
    rw [hw] at ha hc' hb
    exact ⟨a, c, b, hlt.1 h1, hlt.1 h2, ha, hc', hb⟩
  · rintro ⟨a, c, b, h1, h2, ha, hc', hb⟩
    exact ⟨τ a, τ c, τ b, hlt.2 h1, hlt.2 h2, by rwa [hw], by rwa [hw], by rwa [hw]⟩
  · rintro ⟨⟨c, h⟩, htop⟩
    obtain ⟨c, rfl⟩ := hs c
    rw [hw] at h
    rw [← ht, hw] at htop
    exact ⟨⟨c, h⟩, htop⟩
  · rintro ⟨⟨c, h⟩, htop⟩
    exact ⟨⟨τ c, by rwa [hw]⟩, by rwa [← ht, hw]⟩
  · rintro ⟨c, i, j, hij, hi, hj⟩
    obtain ⟨c, rfl⟩ := hs c
    exact ⟨c, i, j, hij, (hc c i).1 hi, (hc c j).1 hj⟩
  · rintro ⟨c, i, j, hij, hi, hj⟩
    exact ⟨τ c, i, j, hij, (hc c i).2 hi, (hc c j).2 hj⟩

/-- **VIII.J, the checks.** When every endpoint, after clipping, is a constant or `±∞`, or
every endpoint is the same anchor plus a constant or `±∞`, never-wins, gaps, missing sinks and
overlaps come out the same for every two finite anchors `α` and `β`. -/
theorem checks_anchor {V : Type*} (anch : Bool) (α β : ℚ) (B : EBody V) (PS : EScope) :
    (∀ i, NeverWins (B.eval anch β) (PS.eval anch β) i ↔
        NeverWins (B.eval anch α) (PS.eval anch α) i) ∧
      (HasGap (B.eval anch β) (PS.eval anch β) ↔ HasGap (B.eval anch α) (PS.eval anch α)) ∧
      (MissingSink (B.eval anch β) (PS.eval anch β) ↔
        MissingSink (B.eval anch α) (PS.eval anch α)) ∧
      (HasOverlap (B.eval anch β) (PS.eval anch β) ↔
        HasOverlap (B.eval anch α) (PS.eval anch α)) :=
  checks_transfer (shift (step anch α β)) (shift_le_shift _) (shift_surjective _) (shift_top _)
    (covers_anchor anch α β B PS)

/-! ## Clipping keeps the form -/

/-- The larger of two endpoints in the same form. -/
def End.max : End → End → End
  | .negInf, e => e
  | e, .negInf => e
  | .posInf, _ => .posInf
  | _, .posInf => .posInf
  | .fin x, .fin y => .fin (Max.max x y)

/-- The smaller of two endpoints in the same form. -/
def End.min : End → End → End
  | .posInf, e => e
  | e, .posInf => e
  | .negInf, _ => .negInf
  | _, .negInf => .negInf
  | .fin x, .fin y => .fin (Min.min x y)

theorem eval_fin_mono (anch : Bool) (α : ℚ) : Monotone fun x => End.eval anch α (.fin x) := by
  intro x y h
  simp only [End.eval, QBar.ofRat_le_ofRat]
  cases anch
  · simpa using h
  · simpa using h

theorem End.eval_max (anch : Bool) (α : ℚ) (e f : End) :
    (e.max f).eval anch α = Max.max (e.eval anch α) (f.eval anch α) := by
  cases e <;> cases f <;>
    first
    | exact (max_eq_right bot_le).symm
    | exact (max_eq_left bot_le).symm
    | exact (max_eq_left le_top).symm
    | exact (max_eq_right le_top).symm
    | exact (eval_fin_mono anch α).map_max
    | skip

theorem End.eval_min (anch : Bool) (α : ℚ) (e f : End) :
    (e.min f).eval anch α = Min.min (e.eval anch α) (f.eval anch α) := by
  cases e <;> cases f <;>
    first
    | exact (min_eq_right le_top).symm
    | exact (min_eq_left le_top).symm
    | exact (min_eq_left bot_le).symm
    | exact (min_eq_right bot_le).symm
    | exact (eval_fin_mono anch α).map_min
    | skip

/-- Clipping, in the same form. -/
def EScope.inter (S T : EScope) : EScope := ⟨S.lo.max T.lo, S.hi.min T.hi⟩

/-- **Clipping.** Clipping by a parent takes the larger start and the smaller end, and keeps
every endpoint in the same form, so the checks also run on each clipped body. -/
theorem EScope.eval_inter (anch : Bool) (α : ℚ) (S T : EScope) :
    (S.inter T).eval anch α = (S.eval anch α).inter (T.eval anch α) := by
  simp only [EScope.eval, EScope.inter, Scope.inter, End.eval_max, End.eval_min]

/-! ## Pieces -/

open Classical in
/-- The piece of `c` among the points `X`: `2·#{x ∈ X : x < c}`, plus 1 if `c ∈ X`. The
pieces are the points of `X` and the open stretches between neighbours. -/
noncomputable def piece (X : Finset QBar) (c : QBar) : ℕ :=
  2 * (X.filter (· < c)).card + if c ∈ X then 1 else 0

theorem piece_le (X : Finset QBar) (c : QBar) : piece X c ≤ 2 * X.card := by
  classical
  unfold piece
  split_ifs with h
  · have : (X.filter (· < c)).card ≤ (X.erase c).card :=
      Finset.card_le_card fun x hx => by
        rw [Finset.mem_filter] at hx
        exact Finset.mem_erase.2 ⟨hx.2.ne, hx.1⟩
    have h2 := Finset.card_erase_of_mem h
    have h3 := Finset.card_pos.2 ⟨c, h⟩
    omega
  · have := Finset.card_filter_le X (· < c)
    omega

theorem card_filter_lt_succ {X : Finset QBar} {c c' x : QBar} (hx : x ∈ X) (hcx : c ≤ x)
    (hxc : x < c') :
    (X.filter (· < c)).card + 1 ≤ (X.filter (· < c')).card := by
  classical
  have hsub : insert x (X.filter (· < c)) ⊆ X.filter (· < c') := by
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact Finset.mem_filter.2 ⟨hx, hxc⟩
    · rw [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, hy.2.trans (hcx.trans_lt hxc)⟩
  have hnot : x ∉ X.filter (· < c) := fun h => absurd hcx (not_le.2 (Finset.mem_filter.1 h).2)
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot] at this
  exact this

theorem piece_mono (X : Finset QBar) : Monotone (piece X) := by
  classical
  intro c c' h
  rcases h.lt_or_eq with h | rfl
  · unfold piece
    by_cases hc : c ∈ X
    · have := card_filter_lt_succ hc le_rfl h
      split_ifs <;> omega
    · have : (X.filter (· < c)).card ≤ (X.filter (· < c')).card :=
        Finset.card_le_card fun x hx => by
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.trans h⟩
      split_ifs <;> omega
  · exact le_rfl

/-- Two coordinates in the same piece lie on the same side of every point of `X`. -/
theorem piece_eq {X : Finset QBar} {c c' : QBar} (h : piece X c = piece X c') :
    ∀ x ∈ X, (x ≤ c ↔ x ≤ c') ∧ (c ≤ x ↔ c' ≤ x) := by
  classical
  -- First: no point of `X` lies in `[c, c']` when `c < c'` and the pieces agree.
  have key : ∀ {a b : QBar}, a < b → piece X a = piece X b → ∀ x ∈ X, ¬ (a ≤ x ∧ x ≤ b) := by
    intro a b hab hp x hx ⟨hax, hxb⟩
    unfold piece at hp
    rcases hxb.lt_or_eq with hxb | rfl
    · have := card_filter_lt_succ hx hax hxb
      split_ifs at hp <;> omega
    · rcases hax.lt_or_eq with hax | rfl
      · have : (X.filter (· < a)).card ≤ (X.filter (· < x)).card :=
          Finset.card_le_card fun y hy => by
            rw [Finset.mem_filter] at hy ⊢
            exact ⟨hy.1, hy.2.trans hax⟩
        by_cases ha : a ∈ X
        · have := card_filter_lt_succ ha le_rfl hax
          rw [ite_eq_left ha, ite_eq_left hx] at hp
          omega
        · rw [ite_eq_right ha, ite_eq_left hx] at hp
          omega
      · exact absurd hab (lt_irrefl _)
  have side : ∀ {a b : QBar}, a ≤ b → piece X a = piece X b →
      ∀ x ∈ X, (x ≤ a ↔ x ≤ b) ∧ (a ≤ x ↔ b ≤ x) := by
    intro a b hab hp x hx
    rcases hab.lt_or_eq with hab | rfl
    · have hk := key hab hp x hx
      refine ⟨⟨fun h => h.trans hab.le, fun h => ?_⟩, ⟨fun h => ?_, fun h => hab.le.trans h⟩⟩
      · by_contra hn
        exact hk ⟨(not_le.1 hn).le, h⟩
      · by_contra hn
        exact hk ⟨h, (not_le.1 hn).le⟩
    · exact ⟨Iff.rfl, Iff.rfl⟩
  rcases le_total c c' with hcc | hcc
  · exact side hcc h
  · intro x hx
    obtain ⟨h1, h2⟩ := side hcc h.symm x hx
    exact ⟨h1.symm, h2.symm⟩

/-- The endpoints of the clipped entries `S_i ∩ P`. -/
def endsOf {V : Type*} (E : Body V) (P : Scope) : Finset QBar :=
  (E.flatMap fun e => [(e.1.inter P).lo, (e.1.inter P).hi]).toFinset

theorem card_endsOf {V : Type*} (E : Body V) (P : Scope) : (endsOf E P).card ≤ 2 * E.length := by
  refine (List.toFinset_card_le _).trans (le_of_eq ?_)
  induction E with
  | nil => rfl
  | cons e E ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    ring

theorem covers_iff_inter {V : Type*} {E : Body V} {P : Scope} {c : QBar} {i : ℕ} :
    Covers E P c i ↔ 1 ≤ i ∧ ∃ e, E[i - 1]? = some e ∧ c ∈ e.1.inter P := by
  unfold Covers
  simp only [Scope.mem_inter]

/-- **VIII.J, the pieces.** The endpoints of the `n` clipped entries cut `ℚ̄` into at most
`4n + 1` pieces: `piece` takes values in `0, …, 4n`, and each piece is an interval because
`piece` is monotone. On each piece the set of covering entries, and so the winner, is
constant. -/
theorem pieces {V : Type*} (E : Body V) (P : Scope) :
    Monotone (piece (endsOf E P)) ∧ (∀ c, piece (endsOf E P) c ≤ 4 * E.length) ∧
      ∀ c c', piece (endsOf E P) c = piece (endsOf E P) c' →
        (∀ i, Covers E P c i ↔ Covers E P c' i) ∧ winner E P c = winner E P c' := by
  refine ⟨piece_mono _, fun c => (piece_le _ c).trans (by have := card_endsOf E P; omega),
    fun c c' h => ?_⟩
  have hs := piece_eq h
  have hcov : ∀ i, Covers E P c i ↔ Covers E P c' i := by
    intro i
    rw [covers_iff_inter, covers_iff_inter]
    refine and_congr_right fun _ => exists_congr fun e => and_congr_right fun he => ?_
    have hmem : (e.1.inter P).lo ∈ endsOf E P ∧ (e.1.inter P).hi ∈ endsOf E P := by
      unfold endsOf
      simp only [List.mem_toFinset, List.mem_flatMap]
      exact ⟨⟨e, List.mem_of_getElem? he, by simp⟩, ⟨e, List.mem_of_getElem? he, by simp⟩⟩
    rw [Scope.mem_def, Scope.mem_def, (hs _ hmem.1).1, (hs _ hmem.2).2]
  exact ⟨hcov, winner_eq_of_covers hcov⟩

end Isn
