import IsnProofs.OneWinner

/-!
# VIII.H. Comparisons are exact

**Claim.** For every finite union `U` of intervals in `ℚ̄` (open, closed, half-open or single
points), some stream with only closed scopes reads 1 exactly on `U` and 0 everywhere else.
Write, in this order:

1. `[⇒] : 0`;
2. for each interval of `U`, its closure with value 1;
3. `[pₜ] : 0` for each `p` in `closure U \ U`.

An interval is given by its two endpoints in `ℚ̄`, each open or closed. Its closure is written
as the closed scope with the same endpoints, and `closure U` is the union of those scopes. For
an interval with at least one point this is its closure in `ℚ̄`. For an empty interval such as
`(1, 1)` the closed scope `[1, 1]` is not empty. The construction still works, because step 3
uses the same union, so it adds `[1ₜ] : 0` unless `U` contains 1.
-/

namespace Isn

open Classical

/-- An interval of `ℚ̄`: two endpoints, each closed (`true`) or open (`false`). -/
structure Ival where
  lo : QBar
  hi : QBar
  loC : Bool
  hiC : Bool

namespace Ival

/-- `c` lies in the interval. -/
def Mem (I : Ival) (c : QBar) : Prop :=
  (if I.loC then I.lo ≤ c else I.lo < c) ∧ (if I.hiC then c ≤ I.hi else c < I.hi)

/-- The closure of the interval, written as the closed scope with the same endpoints. -/
def closure (I : Ival) : Scope := ⟨I.lo, I.hi⟩

theorem mem_closure {I : Ival} {c : QBar} (h : I.Mem c) : c ∈ I.closure := by
  obtain ⟨h1, h2⟩ := h
  refine Scope.mem_def.2 ⟨?_, ?_⟩
  · split_ifs at h1
    · exact h1
    · exact h1.le
  · split_ifs at h2
    · exact h2
    · exact h2.le

/-- A point of the closure that is not in the interval is one of its endpoints. -/
theorem eq_end {I : Ival} {c : QBar} (h : c ∈ I.closure) (hn : ¬ I.Mem c) :
    c = I.lo ∨ c = I.hi := by
  by_contra hne
  obtain ⟨hl, hh⟩ := not_or.1 hne
  obtain ⟨h1, h2⟩ := Scope.mem_def.1 h
  have hlo : I.lo < c := lt_of_le_of_ne h1 (Ne.symm hl)
  have hhi : c < I.hi := lt_of_le_of_ne h2 hh
  apply hn
  constructor
  · split_ifs
    · exact hlo.le
    · exact hlo
  · split_ifs
    · exact hhi.le
    · exact hhi

end Ival

/-- `c ∈ U` for the finite union `U` of a list of intervals. -/
def InU (U : List Ival) (c : QBar) : Prop := ∃ I ∈ U, I.Mem c

/-- `c ∈ closure U`, the union of the closures. -/
def InClosure (U : List Ival) (c : QBar) : Prop := ∃ I ∈ U, c ∈ I.closure

/-- The endpoints of the intervals. -/
def ends (U : List Ival) : List QBar := U.flatMap fun I => [I.lo, I.hi]

/-- The points of `closure U \ U`, found among the endpoints. -/
noncomputable def missing (U : List Ival) : List QBar :=
  (ends U).filter fun p => decide (InClosure U p ∧ ¬ InU U p)

/-- `closure U \ U` contains only endpoints, so the finite list `missing U` holds all of it. -/
theorem mem_missing {U : List Ival} {c : QBar} :
    c ∈ missing U ↔ InClosure U c ∧ ¬ InU U c := by
  unfold missing
  rw [List.mem_filter, decide_eq_true_eq]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨I, hI, hc⟩ := h.1
  have hend := Ival.eq_end hc fun hm => h.2 ⟨I, hI, hm⟩
  unfold ends
  rw [List.mem_flatMap]
  refine ⟨I, hI, ?_⟩
  rcases hend with rfl | rfl <;> simp

/-- Step 1: `[⇒] : 0`. -/
def baseE : Body Expr := [(Scope.line, .lit (.q 0))]

/-- Step 2: each closure with value 1. -/
def closE (U : List Ival) : Body Expr := U.map fun I => (I.closure, .lit (.q 1))

/-- Step 3: `[pₜ] : 0` for each `p ∈ closure U \ U`. -/
noncomputable def ptsE (U : List Ival) : Body Expr := (missing U).map fun p => (⟨p, p⟩, .lit (.q 0))

/-- The stream of VIII.H, in this order. Every scope is closed. -/
noncomputable def cmpBody (U : List Ival) : Body Expr := baseE ++ closE U ++ ptsE U

/-- A program in which the stream `s` has the body `cmpBody U`. -/
noncomputable def cmpProg (s : Name) (U : List Ival) : Prog :=
  fun t _ => if t = s then cmpBody U else []

/-! ## Winners of literal parts -/

theorem winner_exists_of_mem {V : Type*} {F : Body V} {P : Scope} {c : QBar} {e : Scope × V}
    (he : e ∈ F) (hc : c ∈ e.1) (hP : c ∈ P) : ∃ w : ℕ, winner F P c = w := by
  rcases winner_cases F P c with h | h
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 he
    exact absurd ⟨by omega, e, by simpa using hi, hc, hP⟩ (winner_eq_bot.1 h (i + 1))
  · exact h

theorem winner_bot_of_forall {V : Type*} {F : Body V} {P : Scope} {c : QBar}
    (h : ∀ e ∈ F, c ∉ e.1) : winner F P c = ⊥ :=
  winner_eq_bot.2 fun _ hi => by
    obtain ⟨-, e, he, hc, -⟩ := hi
    exact h e (List.mem_of_getElem? he) hc

/-- A read whose winner lies in a part `F` of its body where every value is the literal `r`,
with nothing after `F` covering `c`, reads `r`. -/
theorem reads_lit_part {p : Prog} {q : Query} {E F G : Body Expr} {r : Res}
    (hb : q.body p = E ++ F ++ G) (hF : ∀ e ∈ F, e.2 = .lit r) {w : ℕ}
    (hw : winner F q.P q.c = w) (hG : winner G q.P q.c = ⊥) : Reads p q r := by
  have hw' : winner (q.body p) q.P q.c = ↑(E.length + w) := by
    rw [hb, winner_append_of_bot hG, winner_append_of_coe hw]
  obtain ⟨h1, hle, e, he, -⟩ := winner_entry hw
  have hv : (q.body p)[E.length + w - 1]? = some (e.1, .lit r) := by
    rw [hb, List.getElem?_append_left (by rw [List.length_append]; omega),
      List.getElem?_append_right (by omega), show E.length + w - 1 - E.length = w - 1 by omega,
      he, ← hF e (List.mem_of_getElem? he)]
  exact Reads.win (fun _ => .noval) hw' hv (by simp [reqsE]) (by simp [evalE])

/-! ## The claim -/

theorem cmp_body (s : Name) (U : List Ival) (c : QBar) :
    (Query.top s [] c).body (cmpProg s U) = cmpBody U := by
  simp [Query.body, Query.top, cmpProg]

/-- **VIII.H.** The stream reads 1 at every `c ∈ U` and 0 at every other `c ∈ ℚ̄`. -/
theorem comparisons_exact (s : Name) (U : List Ival) (c : QBar) :
    Reads (cmpProg s U) (Query.top s [] c) (if InU U c then .q 1 else .q 0) := by
  have hb := cmp_body s U c
  have hpt : ∀ e ∈ ptsE U, c ∈ e.1 → c ∈ missing U := by
    intro e he hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    obtain ⟨h1, h2⟩ := Scope.mem_def.1 hc
    rwa [le_antisymm h2 h1]
  have hlitC : ∀ e ∈ ptsE U, e.2 = .lit (.q 0) := by
    intro e he
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 he
    rfl
  have hlitB : ∀ e ∈ closE U, e.2 = .lit (.q 1) := by
    intro e he
    obtain ⟨I, -, rfl⟩ := List.mem_map.1 he
    rfl
  have hlitA : ∀ e ∈ baseE, e.2 = .lit (.q 0) := by
    intro e he
    rw [baseE, List.mem_singleton] at he
    rw [he]
  by_cases hU : InU U c
  · rw [ite_eq_left hU]
    obtain ⟨I, hI, hm⟩ := hU
    obtain ⟨w, hw⟩ := winner_exists_of_mem (F := closE U) (P := Scope.line)
      (List.mem_map_of_mem (f := fun I => (I.closure, Expr.lit (.q 1))) hI)
      (Ival.mem_closure hm) (Scope.mem_line c)
    refine reads_lit_part hb hlitB hw (winner_bot_of_forall fun e he hc => ?_)
    exact (mem_missing.1 (hpt e he hc)).2 ⟨I, hI, hm⟩
  · rw [ite_eq_right hU]
    by_cases hcl : InClosure U c
    · have hm : c ∈ missing U := mem_missing.2 ⟨hcl, hU⟩
      obtain ⟨w, hw⟩ := winner_exists_of_mem (F := ptsE U) (P := Scope.line)
        (List.mem_map_of_mem (f := fun p => ((⟨p, p⟩ : Scope), Expr.lit (.q 0))) hm)
        (Scope.mem_def.2 ⟨le_rfl, le_rfl⟩) (Scope.mem_line c)
      exact reads_lit_part (E := baseE ++ closE U) (G := []) (by rw [hb, cmpBody, List.append_nil])
        hlitC hw (winner_nil _ _)
    · obtain ⟨w, hw⟩ := winner_exists_of_mem (F := baseE) (P := Scope.line)
        (List.mem_singleton_self _) (Scope.mem_line c) (Scope.mem_line c)
      refine reads_lit_part (E := []) (G := closE U ++ ptsE U)
        (by rw [hb, cmpBody, List.nil_append, List.append_assoc]) hlitA hw
        (winner_bot_of_forall fun e he hc => ?_)
      rcases List.mem_append.1 he with he | he
      · obtain ⟨I, hI, rfl⟩ := List.mem_map.1 he
        exact hcl ⟨I, hI, hc⟩
      · exact hcl (mem_missing.1 (hpt e he hc)).1

/-- **VIII.H, exactly.** The stream has exactly one reading at each `c`: 1 on `U`, 0 elsewhere. -/
theorem comparisons_exact_iff (s : Name) (U : List Ival) (c : QBar) (r : Res) :
    Reads (cmpProg s U) (Query.top s [] c) r ↔ r = if InU U c then .q 1 else .q 0 :=
  ⟨fun h => Read.det h (comparisons_exact s U c), fun h => h ▸ comparisons_exact s U c⟩

end Isn
