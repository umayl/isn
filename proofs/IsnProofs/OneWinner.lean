import IsnProofs.Defs

/-!
# VIII.B. One winner

**Claim.** For every body, parent and coordinate, at most one entry wins. A reading that
finishes has exactly one value. A plain value has exactly one supplying line; a block has
one per key; a gap has none.
-/

namespace Isn

section

variable {V : Type*}

/-- The covering set `{i : c ∈ S_i ∩ P}` is empty or has exactly one maximum. -/
theorem coverSet_empty_or_unique_max (E : Body V) (P : Scope) (c : QBar) :
    coverSet E P c = ∅ ∨ ∃! w, IsGreatest (coverSet E P c : Set ℕ) w := by
  rcases (coverSet E P c).eq_empty_or_nonempty with h | h
  · exact Or.inl h
  · refine Or.inr ⟨(coverSet E P c).max' h, ?_, fun w hw => ?_⟩
    · exact ⟨Finset.max'_mem _ h, fun j hj => Finset.le_max' _ j hj⟩
    · exact IsGreatest.unique hw ⟨Finset.max'_mem _ h, fun j hj => Finset.le_max' _ j hj⟩

/-- At most one entry wins: the winner is that maximum, and `⊥` exactly when the covering
set is empty. -/
theorem winner_spec (E : Body V) (P : Scope) (c : QBar) :
    (winner E P c = ⊥ ↔ coverSet E P c = ∅) ∧
    ∀ w : ℕ, winner E P c = w ↔ IsGreatest (coverSet E P c : Set ℕ) w := by
  refine ⟨Finset.max_eq_bot, fun w => ?_⟩
  rw [winner_eq_coe]
  constructor
  · rintro ⟨hw, hmax⟩
    exact ⟨mem_coverSet.2 hw, fun j hj => hmax j (mem_coverSet.1 hj)⟩
  · rintro ⟨hw, hmax⟩
    exact ⟨mem_coverSet.1 hw, fun j hj => hmax (mem_coverSet.2 hj)⟩

/-- At most one entry wins. -/
theorem at_most_one_winner {E : Body V} {P : Scope} {c : QBar} {w w' : ℕ}
    (h : IsGreatest (coverSet E P c : Set ℕ) w) (h' : IsGreatest (coverSet E P c : Set ℕ) w') :
    w = w' :=
  h.unique h'

end

/-- A reading that finishes has exactly one value. -/
theorem Read.det {p : Prog} {G : Query → Prop} :
    ∀ {q : Query} {r₁ : Res}, Read p G q r₁ → ∀ {r₂ : Res}, Read p G q r₂ → r₁ = r₂ := by
  intro q r₁ h₁
  induction h₁ with
  | gap h =>
    intro r₂ h₂
    cases h₂ with
    | gap _ => rfl
    | win o hw _ _ _ => rw [h] at hw; exact absurd hw WithBot.bot_ne_coe
  | @win q w S v o hw hv hG hr ih =>
    intro r₂ h₂
    cases h₂ with
    | gap h => rw [h] at hw; exact absurd hw WithBot.bot_ne_coe
    | @win _ w' S' v' o' hw' hv' hG' hr' =>
      have hww : w = w' := WithBot.coe_inj.1 (hw.symm.trans hw')
      subst hww
      rw [hv] at hv'
      simp only [Option.some.injEq, Prod.mk.injEq] at hv'
      obtain ⟨rfl, rfl⟩ := hv'
      exact (evalE_agree _ v o o' fun rq h1 h2 => ih rq h1 (hr' rq h2)).1

/-- A plain reading has exactly one supplying line, and a gap has none: either no entry
covers `c` and the reading is no value, or exactly one entry `w` wins and the reading is its
value evaluated at `c`. -/
theorem Read.supplier {p : Prog} {G : Query → Prop} {q : Query} {r : Res} (h : Read p G q r) :
    (winner (q.body p) q.P q.c = ⊥ ∧ r = .noval) ∨
    ∃! w : ℕ, winner (q.body p) q.P q.c = w ∧ ∃ S v o, (q.body p)[w - 1]? = some (S, v) ∧
      r = evalE o (q.frame w S) v := by
  cases h with
  | gap h => exact Or.inl ⟨h, rfl⟩
  | @win _ w S v o hw hv _ _ =>
    refine Or.inr ⟨w, ⟨hw, S, v, o, hv, rfl⟩, fun w' hw' => ?_⟩
    exact WithBot.coe_inj.1 (hw'.1.symm.trans hw)

section Blocks

variable {K W X : Type*} [DecidableEq K]

/-- A block has one supplying line per key: each `F_k` has at most one winner, and the
block reading maps a key to a reading exactly when its `F_k` has one. -/
theorem blockRead_one_per_key (R : Body W → Scope → QBar → X) (E : Body (Block K W))
    (P : Scope) (c : QBar) (m : K → Option X) (h : blockRead R E P c = some m) (k : K) :
    (m k = none ↔ coverSet (flat E P k) P c = ∅) ∧
    ∀ x, m k = some x → ∃! w, IsGreatest (coverSet (flat E P k) P c : Set ℕ) w := by
  unfold blockRead at h
  split_ifs at h with h0
  simp only [Option.some.injEq] at h
  subst h
  dsimp only
  refine ⟨?_, fun x hx => ?_⟩
  · split_ifs with h1
    · simp [(winner_spec _ _ _).1.1 h1]
    · simp only [false_iff]
      exact fun h2 => h1 ((winner_spec _ _ _).1.2 h2)
  · split_ifs at hx with h1
    rcases coverSet_empty_or_unique_max (flat E P k) P c with h2 | h2
    · exact absurd ((winner_spec _ _ _).1.2 h2) h1
    · exact h2

/-- A gap has no block reading at all. -/
theorem blockRead_gap (R : Body W → Scope → QBar → X) (E : Body (Block K W)) (P : Scope)
    (c : QBar) : blockRead R E P c = none ↔ coverSet E P c = ∅ := by
  unfold blockRead
  split_ifs with h
  · simp [(winner_spec _ _ _).1.1 h]
  · simp only [false_iff]
    exact fun h2 => h ((winner_spec _ _ _).1.2 h2)

end Blocks

end Isn
