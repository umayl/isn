import IsnProofs.Defs

/-!
# VIII.C. Swapping neighbours

**Claim.** Let `E'` be `E` with entries `i` and `i+1` exchanged, and let
`O = S_i ∩ S_{i+1} ∩ P`. At every `c ∉ O`, `E` and `E'` choose the same entry, and so does
every same-coordinate read beneath it. A reading at `c ∉ O` can differ only through a read of
the stream at some coordinate inside `O`. If `O` is empty, `E` and `E'` read the same
everywhere. Hence entries whose scopes are pairwise disjoint within `P` may be written in any
order.

Entries `i` and `i + 1` are `x` and `y` in `A ++ x :: y :: B` with `|A| = i - 1`.
-/

namespace Isn

section Winners

variable {V : Type*}

/-- Exchanging two neighbours that do not both cover `c` keeps the covering entries at `c`. -/
theorem swap_sameAt (A B : Body V) (x y : Scope × V) {c : QBar} (h : ¬ (c ∈ x.1 ∧ c ∈ y.1)) :
    SameAt c (A ++ x :: y :: B) (A ++ y :: x :: B) := by
  unfold SameAt covering
  simp only [List.filter_append, List.filter_cons]
  by_cases hx : c ∈ x.1 <;> by_cases hy : c ∈ y.1 <;> simp_all

/-- **VIII.C, winners.** At every `c ∉ O`, `E` and `E'` choose the same entry, and so does every
same-coordinate read beneath it. -/
theorem swap_same_entry (A B : Body V) (x y : Scope × V) (P : Scope) {c : QBar}
    (hc : ¬ (c ∈ x.1 ∧ c ∈ y.1 ∧ c ∈ P)) (n : ℕ) :
    nestedEntry P c n (A ++ x :: y :: B) = nestedEntry P c n (A ++ y :: x :: B) :=
  SameAt.nestedEntry n fun hP => swap_sameAt A B x y fun h => hc ⟨h.1, h.2, hP⟩

/-- Entries pairwise disjoint within `P` have at most one covering entry at each `c ∈ P`. -/
theorem covering_length_le_one {E : Body V} {P : Scope}
    (h : E.Pairwise fun e f => ∀ c ∈ P, ¬ (c ∈ e.1 ∧ c ∈ f.1)) {c : QBar} (hc : c ∈ P) :
    (covering c E).length ≤ 1 := by
  induction h with
  | nil => simp [covering]
  | @cons e l he _ ih =>
    unfold covering at *
    rw [List.filter_cons]
    split_ifs with h1
    · have : l.filter (fun e => decide (c ∈ e.1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro f hf hcf
        exact he f hf c hc ⟨by simpa using h1, by simpa using hcf⟩
      simp [this]
    · exact ih

/-- A permutation of a list with at most one covering entry has the same covering entries. -/
theorem sameAt_of_perm {E E' : Body V} {c : QBar} (hperm : E'.Perm E)
    (h : (covering c E).length ≤ 1) : SameAt c E E' := by
  have hp : (covering c E').Perm (covering c E) := hperm.filter _
  unfold SameAt
  match hl : covering c E, h with
  | [], _ => rw [hl] at hp; exact (List.Perm.eq_nil hp).symm
  | [a], _ => rw [hl] at hp; exact (List.perm_singleton.1 hp).symm

/-- **VIII.C, any order, winners.** Entries whose scopes are pairwise disjoint within `P`
choose the same entry at every coordinate and every depth, in any order. -/
theorem perm_same_entry {E E' : Body V} {P : Scope} (hperm : E'.Perm E)
    (h : E.Pairwise fun e f => ∀ c ∈ P, ¬ (c ∈ e.1 ∧ c ∈ f.1)) (c : QBar) (n : ℕ) :
    nestedEntry P c n E = nestedEntry P c n E' :=
  SameAt.nestedEntry n fun hc => sameAt_of_perm hperm (covering_length_le_one h hc)

end Winners

/-! ## Readings -/

/-- Exchange entries `i` and `i + 1`, counted from 1. -/
def swapBody {α : Type*} (i : ℕ) (E : List α) : List α :=
  match E.drop (i - 1) with
  | x :: y :: B => E.take (i - 1) ++ y :: x :: B
  | _ => E

/-- The program with entries `i` and `i + 1` of every body of `s` exchanged. -/
def swapProg (p : Prog) (s : Name) (i : ℕ) : Prog :=
  fun t args => if t = s then swapBody i (p t args) else p t args

/-- The read `q` is a read of `s` at a coordinate in `O = S_i ∩ S_{i+1} ∩ P`. -/
def InO (p : Prog) (s : Name) (i : ℕ) (q : Query) : Prop :=
  q.s = s ∧ ∃ x y, (p s q.args)[i - 1]? = some x ∧ (p s q.args)[i]? = some y ∧
    q.c ∈ x.1 ∧ q.c ∈ y.1 ∧ q.c ∈ q.P

theorem swapBody_sameAt {α : Type*} {i : ℕ} (hi : 1 ≤ i) {E : Body α} {c : QBar}
    (h : ¬ ∃ x y, E[i - 1]? = some x ∧ E[i]? = some y ∧ c ∈ x.1 ∧ c ∈ y.1) :
    SameAt c E (swapBody i E) := by
  unfold swapBody
  split
  · rename_i x y B heq
    have hE := List.take_append_drop (i - 1) E
    rw [heq] at hE
    have hx : E[i - 1]? = some x := by
      have := congrArg (·[0]?) heq
      simpa [List.getElem?_drop] using this
    have hy : E[i]? = some y := by
      have := congrArg (·[1]?) heq
      simp only [List.getElem?_drop, List.getElem?_cons_succ, List.getElem?_cons_zero] at this
      rwa [show i - 1 + 1 = i by omega] at this
    conv_lhs => rw [← hE]
    exact swap_sameAt _ _ x y fun h' => h ⟨x, y, hx, hy, h'.1, h'.2⟩
  · exact SameAt.refl _ _

theorem swapBody_getElem {α : Type*} {i : ℕ} (hi : 1 ≤ i) (E : List α) :
    (swapBody i E)[i - 1]? = (if (E.drop (i - 1)).length ≥ 2 then E[i]? else E[i - 1]?) ∧
    (swapBody i E)[i]? = (if (E.drop (i - 1)).length ≥ 2 then E[i - 1]? else E[i]?) := by
  unfold swapBody
  split
  · rename_i x y B heq
    have hx : E[i - 1]? = some x := by
      have := congrArg (·[0]?) heq
      simpa [List.getElem?_drop] using this
    have hy : E[i]? = some y := by
      have := congrArg (·[1]?) heq
      simp only [List.getElem?_drop, List.getElem?_cons_succ, List.getElem?_cons_zero] at this
      rwa [show i - 1 + 1 = i by omega] at this
    have hl : (E.take (i - 1)).length = i - 1 := by
      have : (E.drop (i - 1)).length = B.length + 2 := by rw [heq]; simp
      simp [List.length_take]
      simp at this
      omega
    rw [heq, hx, hy]
    simp only [List.length_cons, ge_iff_le]
    constructor
    · rw [List.getElem?_append_right (by omega), hl]; simp
    · rw [List.getElem?_append_right (by omega), hl, show i - (i - 1) = 1 by omega]; simp
  · rename_i hne
    have : ¬ (E.drop (i - 1)).length ≥ 2 := by
      intro h2
      match hd : E.drop (i - 1), h2 with
      | x :: y :: B, _ => exact hne x y B hd
    rw [ite_eq_right this, ite_eq_right this]
    exact ⟨rfl, rfl⟩

theorem inO_swapProg {p : Prog} {s : Name} {i : ℕ} (hi : 1 ≤ i) {q : Query} :
    InO (swapProg p s i) s i q ↔ InO p s i q := by
  unfold InO swapProg
  simp only [ite_true]
  obtain ⟨h1, h2⟩ := swapBody_getElem hi (p s q.args)
  rw [h1, h2]
  split_ifs
  · constructor
    · rintro ⟨hs, x, y, hx, hy, h⟩
      exact ⟨hs, y, x, hy, hx, h.2.1, h.1, h.2.2⟩
    · rintro ⟨hs, x, y, hx, hy, h⟩
      exact ⟨hs, y, x, hy, hx, h.2.1, h.1, h.2.2⟩
  · exact Iff.rfl

/-- **VIII.C, readings.** A reading at `c ∉ O` that reads `s` nowhere inside `O` (the guard) is
the same after the swap: it can differ only through a read of the stream inside `O`. -/
theorem swap_read {p : Prog} {s : Name} {i : ℕ} (hi : 1 ≤ i) {G : Query → Prop}
    (hGq : GuardOK G) (hG : ∀ q, G q → ¬ InO p s i q)
    {q : Query} (hq : ¬ InO p s i q) (hup : q.upto = none) {r : Res}
    (h : Read p G q r) : Read (swapProg p s i) G q r := by
  have key : ∀ q : Query, ¬ InO p s i q → q.c ∈ q.P →
      SameAt q.c (p q.s q.args) (swapProg p s i q.s q.args) := by
    intro q hq hm
    unfold swapProg
    split_ifs with hs
    · subst hs
      exact swapBody_sameAt hi fun ⟨x, y, hx, hy, h1, h2⟩ => hq ⟨rfl, x, y, hx, hy, h1, h2, hm⟩
    · exact SameAt.refl _ _
  exact Read.sim_sameAt hGq (fun q hg _ hm => key q (hG q hg) hm) h
    (corr_top hup fun hm => key q hq hm)

/-- The converse direction of `swap_read`: `O` is the same set after the swap. -/
theorem swap_read_symm {p : Prog} {s : Name} {i : ℕ} (hi : 1 ≤ i) {G : Query → Prop}
    (hGq : GuardOK G) (hG : ∀ q, G q → ¬ InO p s i q)
    {q : Query} (hq : ¬ InO p s i q) (hup : q.upto = none) {r : Res}
    (h : Read (swapProg p s i) G q r) : Read p G q r := by
  have key : ∀ q : Query, ¬ InO p s i q → q.c ∈ q.P →
      SameAt q.c (swapProg p s i q.s q.args) (p q.s q.args) := by
    intro q hq hm
    unfold swapProg
    split_ifs with hs
    · subst hs
      exact (swapBody_sameAt hi fun ⟨x, y, hx, hy, h1, h2⟩ =>
        hq ⟨rfl, x, y, hx, hy, h1, h2, hm⟩).symm
    · exact SameAt.refl _ _
  exact Read.sim_sameAt hGq (fun q hg _ hm => key q (hG q hg) hm) h
    (corr_top hup fun hm => key q hq hm)

/-- **VIII.C, `O` empty.** If `S_i ∩ S_{i+1}` is empty in every body of `s`, the swap changes no
reading anywhere. -/
theorem swap_reads_iff {p : Prog} {s : Name} {i : ℕ} (hi : 1 ≤ i)
    (hO : ∀ args x y, (p s args)[i - 1]? = some x → (p s args)[i]? = some y →
      ∀ c, ¬ (c ∈ x.1 ∧ c ∈ y.1))
    {q : Query} (hup : q.upto = none) {r : Res} :
    Reads p q r ↔ Reads (swapProg p s i) q r := by
  have hno : ∀ q, ¬ InO p s i q := by
    rintro q ⟨hs, x, y, hx, hy, h1, h2, -⟩
    exact hO _ x y hx hy _ ⟨h1, h2⟩
  have hGq : GuardOK fun _ => True := fun _ _ _ _ _ _ _ => trivial
  exact ⟨swap_read hi hGq (fun q _ => hno q) (hno q) hup,
    swap_read_symm hi hGq (fun q _ => hno q) (hno q) hup⟩

/-- **VIII.C, any order, readings.** Reorder the entries of `s` by any permutation. A reading
whose reads of `s` all lie where at most one entry covers, within the read's parent, is
unchanged. -/
theorem perm_read {p p' : Prog} {s : Name} (hperm : ∀ args, (p' s args).Perm (p s args))
    (hother : ∀ t, t ≠ s → p' t = p t) {G : Query → Prop} (hGq : GuardOK G)
    (hG : ∀ q, G q → q.s = s → q.c ∈ q.P → (covering q.c (p s q.args)).length ≤ 1)
    {q : Query} (hq : q.s = s → q.c ∈ q.P → (covering q.c (p s q.args)).length ≤ 1)
    (hup : q.upto = none) {r : Res} (h : Read p G q r) : Read p' G q r := by
  have key : ∀ q : Query, (q.s = s → q.c ∈ q.P → (covering q.c (p s q.args)).length ≤ 1) →
      q.c ∈ q.P → SameAt q.c (p q.s q.args) (p' q.s q.args) := by
    intro q hq hm
    by_cases hs : q.s = s
    · rw [hs] at hq ⊢
      exact sameAt_of_perm (hperm _) (hq rfl hm)
    · rw [hother _ hs]
      exact SameAt.refl _ _
  exact Read.sim_sameAt hGq (fun q hg _ hm => key q (hG q hg) hm) h
    (corr_top hup fun hm => key q hq hm)

/-- **VIII.C, any order.** Entries whose scopes are pairwise disjoint may be written in any
order: every reading is unchanged. -/
theorem perm_reads_iff {p p' : Prog} {s : Name} (hperm : ∀ args, (p' s args).Perm (p s args))
    (hother : ∀ t, t ≠ s → p' t = p t)
    (hdis : ∀ args, (p s args).Pairwise fun e f => ∀ c, ¬ (c ∈ e.1 ∧ c ∈ f.1))
    {q : Query} (hup : q.upto = none) {r : Res} : Reads p q r ↔ Reads p' q r := by
  have hGq : GuardOK fun _ => True := fun _ _ _ _ _ _ _ => trivial
  have hdis' : ∀ args, (p s args).Pairwise fun e f => ∀ c ∈ Scope.line, ¬ (c ∈ e.1 ∧ c ∈ f.1) :=
    fun args => (hdis args).imp fun h c _ => h c
  have hlen : ∀ (P : Scope) args c, (covering c (p s args)).length ≤ 1 := fun _ args c =>
    covering_length_le_one (hdis' args) (Scope.mem_line c)
  have hdis2 : ∀ args, (p' s args).Pairwise fun e f => ∀ c ∈ Scope.line, ¬ (c ∈ e.1 ∧ c ∈ f.1) :=
    fun args => ((hperm args).pairwise_iff fun h c hc hh => h c hc ⟨hh.2, hh.1⟩).2 (hdis' args)
  have hlen2 : ∀ args c, (covering c (p' s args)).length ≤ 1 := fun args c =>
    covering_length_le_one (hdis2 args) (Scope.mem_line c)
  constructor
  · exact perm_read hperm hother hGq (fun q _ _ _ => hlen q.P _ _)
      (fun _ _ => hlen q.P _ _) hup
  · exact perm_read (fun args => (hperm args).symm) (fun t ht => (hother t ht).symm) hGq
      (fun q _ _ _ => hlen2 _ _) (fun _ _ => hlen2 _ _) hup

/-! ## Blocks -/

section Blocks

variable {K W X : Type*} [DecidableEq K]

theorem covering_segment_ne_nil {P : Scope} {k : K} {e : Scope × Block K W} {c : QBar}
    (h : covering c (segment P k e) ≠ []) : c ∈ e.1 ∧ c ∈ P := by
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ h
  unfold covering at hz
  rw [List.mem_filter] at hz
  obtain ⟨T, -, hT⟩ := mem_segment.1 hz.1
  have := hz.2
  simp only [decide_eq_true_eq, hT, Scope.mem_inter] at this
  exact this.2

/-- The segments of the swapped entries overlap only within `O`, so each `F_k` keeps its
covering entries at every `c ∉ O`. -/
theorem swap_flat_sameAt (A B : Body (Block K W)) (x y : Scope × Block K W) (P : Scope) (k : K)
    {c : QBar} (hc : ¬ (c ∈ x.1 ∧ c ∈ y.1 ∧ c ∈ P)) :
    SameAt c (flat (A ++ x :: y :: B) P k) (flat (A ++ y :: x :: B) P k) := by
  unfold SameAt
  simp only [flat_append, covering_append]
  simp only [flat, List.flatMap_cons, covering_append]
  by_cases hx : covering c (segment P k x) = []
  · simp [hx]
  · by_cases hy : covering c (segment P k y) = []
    · simp [hy]
    · exact absurd ⟨(covering_segment_ne_nil hx).1, (covering_segment_ne_nil hy).1,
        (covering_segment_ne_nil hx).2⟩ hc

/-- Bodies with the same covering entries at `c` have a winner at `c` together. -/
theorem winner_bot_iff_of_sameAt {V : Type*} {E E' : Body V} {P : Scope} {c : QBar}
    (h : c ∈ P → SameAt c E E') : winner E P c = ⊥ ↔ winner E' P c = ⊥ := by
  by_cases hP : c ∈ P
  · exact ((h hP).winner (P := P)).1
  · simp [winner_of_not_mem hP]

/-- **VIII.C, blocks.** At `c ∉ O` the block reading is the same after the swap, key by key,
for any reading of the `F_k` that depends only on their covering entries. -/
theorem swap_blockRead {P : Scope} (R : Body W → Scope → QBar → X)
    (hR : ∀ F F' : Body W, ∀ c, SameAt c F F' → R F P c = R F' P c)
    (A B : Body (Block K W)) (x y : Scope × Block K W) {c : QBar}
    (hc : ¬ (c ∈ x.1 ∧ c ∈ y.1 ∧ c ∈ P)) :
    blockRead R (A ++ x :: y :: B) P c = blockRead R (A ++ y :: x :: B) P c := by
  have h0 := winner_bot_iff_of_sameAt (E := A ++ x :: y :: B) (E' := A ++ y :: x :: B) (P := P)
    fun hP => swap_sameAt A B x y fun h => hc ⟨h.1, h.2, hP⟩
  unfold blockRead
  by_cases hw : winner (A ++ x :: y :: B) P c = ⊥
  · rw [ite_eq_left hw, ite_eq_left (h0.1 hw)]
  · rw [ite_eq_right hw, ite_eq_right (fun h => hw (h0.2 h))]
    congr 1
    funext k
    have hk := swap_flat_sameAt A B x y P k hc
    have h1 := winner_bot_iff_of_sameAt
      (E := flat (A ++ x :: y :: B) P k) (E' := flat (A ++ y :: x :: B) P k)
      (P := P) fun _ => hk
    by_cases hwk : winner (flat (A ++ x :: y :: B) P k) P c = ⊥
    · rw [ite_eq_left hwk, ite_eq_left (h1.1 hwk)]
    · rw [ite_eq_right hwk, ite_eq_right (fun h => hwk (h1.2 h)), hR _ _ c hk]

end Blocks

end Isn
