import IsnProofs.OneWinner
import Mathlib.Tactic.NormNum

/-!
# VIII.F. Hints preserve readings

**Claim.** Each rewrite in the table in VI changes no reading when its condition holds, and
none of the conditions can be dropped. Merging two adjacent entries with the same value is
the rewrite with two conditions, and one counterexample breaks each.

The rows of the table:

| Long form | Short form | Holds when |
| `[xₜ ⇒ xₜ + ∞ₜ]` | `[xₜ ⇒]` | `x` is finite |
| `[−∞ₜ ⇒ ∞ₜ]` | `[⇒]` | always |
| `[aₜ ⇒ aₜ]` | `[aₜ]` | `a` is not the keyword `undefined` |
| a stream whose one entry is `[⇒] : v` | `name: v` | always |
| `velocity(aₜ, v)` in a block | `velocity: v` | `a` lies at or before the start of the enclosing scope |
| `[a ⇒ b] : v`, then `[b ⇒ c] : v` | `[a ⇒ c] : v` | adjacent, no `progress`, no same-coordinate self-read |

The merge is proved under `a ≤ b ≤ c`, which "adjacent" must mean: with `a = 0`, `b = 2`,
`c = 1` the pair covers `[0, 2]` and the merge only `[0, 1]` (`adjacency_needed`). The
`progress` condition must also cover `progress` reached through a call with inputs, which
passes the caller's clipped scope down (`progress_through_call`).
-/

namespace Isn

open QBar

private theorem mem_finite {a b c : ℚ} (ha : a ≤ c) (hb : c ≤ b) :
    ofRat c ∈ (⟨ofRat a, ofRat b⟩ : Scope) :=
  ⟨ofRat_le_ofRat.2 ha, ofRat_le_ofRat.2 hb⟩

private theorem half_first : ofRat (2⁻¹) ∈ (⟨ofRat 0, ofRat 1⟩ : Scope) :=
  mem_finite (by norm_num) (by norm_num)

private theorem half_joined : ofRat (2⁻¹) ∈ (⟨ofRat 0, ofRat 2⟩ : Scope) :=
  mem_finite (by norm_num) (by norm_num)

private theorem half_before_one {b : QBar} : ofRat (2⁻¹) ∉ (⟨ofRat 1, b⟩ : Scope) :=
  fun h => (by norm_num : ¬ (1 : ℚ) ≤ 2⁻¹) (ofRat_le_ofRat.1 h.1)

private theorem half_from_zero : ofRat (2⁻¹) ∈ (⟨ofRat 0, ⊤⟩ : Scope) :=
  ⟨ofRat_le_ofRat.2 (by norm_num), le_top⟩

/-! ## Scopes as written -/

/-- A scope as written, each written end already evaluated: `none` is an error. -/
inductive SScope where
  /-- `[a ⇒ b]` -/
  | range (lo hi : Option QBar)
  /-- `[a]` -/
  | point (a : Option QBar)
  /-- `[a ⇒]` -/
  | lower (lo : Option QBar)
  /-- `[⇒ b]` -/
  | upper (hi : Option QBar)
  /-- `[⇒]` -/
  | whole

namespace SScope

/-- Desugaring (VII.C): both ends written. -/
def desugar : SScope → Option QBar × Option QBar
  | range a b => (a, b)
  | point a => (a, a)
  | lower a => (a, some ⊤)
  | upper b => (some ⊥, b)
  | whole => (some ⊥, some ⊤)

/-- The core scope, or `none` when an end is an error. -/
def core (S : SScope) : Option Scope :=
  match S.desugar with
  | (some a, some b) => some ⟨a, b⟩
  | _ => none

end SScope

/-- **Infinite end.** For finite `x`, `[xₜ ⇒ xₜ + ∞ₜ]` and `[xₜ ⇒]` are the same scope. -/
theorem infinite_end (x : ℚ) :
    (SScope.range (some (ofRat x)) (QBar.add (ofRat x) ⊤)).core =
      (SScope.lower (some (ofRat x))).core := rfl

/-- **Infinite end, needed.** For `x = −∞` the long form computes `−∞ + ∞`, an error, while the
short form covers everything. -/
theorem infinite_end_needed :
    (SScope.range (some ⊥) (QBar.add ⊥ ⊤)).core = none ∧
      (SScope.lower (some ⊥)).core = some Scope.line := ⟨rfl, rfl⟩

/-- **Whole span.** `[⇒]` desugars to exactly `[−∞ₜ ⇒ ∞ₜ]`. -/
theorem whole_span : (SScope.range (some ⊥) (some ⊤)).core = SScope.whole.core := rfl

/-- **Point.** `[aₜ]` desugars to exactly `[aₜ ⇒ aₜ]`. The keyword `undefined` is not a
coordinate; its catcher `[undefinedₜ]` is outside these proofs (VIII.A). -/
theorem point_scope (a : Option QBar) : (SScope.range a a).core = (SScope.point a).core := rfl

/-- **Named constant.** `name: v` is a stream whose one entry is `[⇒] : v`: this defines the
shorthand. -/
def namedConstant (v : Expr) : Body Expr := [(Scope.line, v)]

theorem named_constant (v : Expr) :
    SScope.whole.core.map (fun S => [(S, v)]) = some (namedConstant v) := rfl

/-! ## The wrapper -/

/-- The scope that `velocity(aₜ, v)`, with `velocity` written `[xₜ ⇒] : v`, contributes to
`F_velocity` from a block entry with scope `S` inside `P`. -/
def wrapperScope (a : QBar) (S P : Scope) : Scope := (⟨a, ⊤⟩ : Scope).inter (S.inter P)

/-- The scope that `velocity: v` contributes. -/
def shortScope (S P : Scope) : Scope := Scope.line.inter (S.inter P)

theorem mem_wrapperScope {a : QBar} {S P : Scope} {c : QBar} :
    c ∈ wrapperScope a S P ↔ a ≤ c ∧ c ∈ S.inter P := by
  rw [wrapperScope, Scope.mem_inter]
  simp only [Scope.mem_def (S := ⟨a, ⊤⟩), le_top, and_true]

theorem mem_shortScope {S P : Scope} {c : QBar} : c ∈ shortScope S P ↔ c ∈ S.inter P := by
  simp [shortScope]

/-- **Wrapper.** The two contributions cover the same coordinates exactly when
`S ∩ P ⊆ [a, +∞]`. -/
theorem wrapper_iff (a : QBar) (S P : Scope) :
    (∀ c, c ∈ wrapperScope a S P ↔ c ∈ shortScope S P) ↔ ∀ c ∈ S.inter P, a ≤ c := by
  simp only [mem_wrapperScope, mem_shortScope]
  constructor
  · intro h c hc
    exact ((h c).2 hc).1
  · intro h c
    exact ⟨fun h' => h'.2, fun h' => ⟨h c h', h'⟩⟩

/-- `S ∩ P ⊆ [a, +∞]` exactly when `a` lies at or before the start of `S ∩ P`, or `S ∩ P` is
empty. -/
theorem wrapper_condition (a : QBar) (T : Scope) :
    (∀ c ∈ T, a ≤ c) ↔ T.hi < T.lo ∨ a ≤ T.lo := by
  constructor
  · intro h
    by_cases hT : T.hi < T.lo
    · exact Or.inl hT
    · exact Or.inr (h T.lo ⟨le_rfl, not_lt.1 hT⟩)
  · rintro (hT | ha) c hc
    · exact absurd (hc.1.trans hc.2) (not_le.2 hT)
    · exact ha.trans hc.1

/-- Where the wrapper's contribution covers `c`, it is the same scope as the shorthand's. -/
theorem wrapperScope_eq {a : QBar} {S P : Scope} (h : ∀ c ∈ S.inter P, a ≤ c) {c : QBar}
    (hc : c ∈ S.inter P) : wrapperScope a S P = shortScope S P := by
  have hlo : a ≤ (S.inter P).lo := h _ ⟨le_rfl, hc.1.trans hc.2⟩
  simp only [wrapperScope, shortScope, Scope.inter, Scope.line] at hlo ⊢
  rw [max_eq_right hlo, max_eq_right bot_le]

section Wrapper

variable {K W X : Type*} [DecidableEq K]

theorem covering_swap_scope {V : Type*} (l₁ l₂ : Body V) (T T' : Scope) (u : V) (c : QBar)
    (h : c ∈ T ↔ c ∈ T') (hT : c ∈ T → T = T') :
    covering c (l₁ ++ (T, u) :: l₂) = covering c (l₁ ++ (T', u) :: l₂) := by
  unfold covering
  simp only [List.filter_append, List.filter_cons]
  by_cases hc : c ∈ T
  · rw [hT hc]
  · have hc' : c ∉ T' := fun h' => hc (h.2 h')
    simp [hc, hc']

theorem segment_wrapper (P S : Scope) (k k' : K) (a : QBar) (u : W)
    (ch₁ ch₂ : Block K W) (c : QBar) (h : ∀ c ∈ S.inter P, a ≤ c) :
    covering c (segment P k' (S, ch₁ ++ (k, ⟨a, ⊤⟩, u) :: ch₂)) =
      covering c (segment P k' (S, ch₁ ++ (k, Scope.line, u) :: ch₂)) := by
  unfold segment
  simp only [List.filter_append, List.filter_cons, List.map_append]
  by_cases hk : k = k'
  · subst hk
    simp only [decide_true, ↓reduceIte, List.map_cons]
    have h1 := (wrapper_iff a S P).2 h c
    have h2 : c ∈ wrapperScope a S P → wrapperScope a S P = shortScope S P := fun hc =>
      wrapperScope_eq h (mem_wrapperScope.1 hc).2
    exact covering_swap_scope _ _ _ _ u c h1 h2
  · simp [hk]

/-- **Wrapper, readings.** If `a` lies at or before the start of the enclosing scope, writing
`velocity: v` for `velocity(aₜ, v)` changes no block reading anywhere, for any reading of the
`F_k` that depends only on their covering entries. -/
theorem wrapper_blockRead {P : Scope} (R : Body W → Scope → QBar → X)
    (hR : ∀ F F' : Body W, ∀ c, SameAt c F F' → R F P c = R F' P c)
    (A B : Body (Block K W)) (S : Scope) (k : K) (a : QBar) (u : W) (ch₁ ch₂ : Block K W)
    (h : ∀ c ∈ S.inter P, a ≤ c) (c : QBar) :
    blockRead R (A ++ (S, ch₁ ++ (k, ⟨a, ⊤⟩, u) :: ch₂) :: B) P c =
      blockRead R (A ++ (S, ch₁ ++ (k, Scope.line, u) :: ch₂) :: B) P c := by
  have hw : ∀ (V : Type _) (E E' : Body V), E.map Prod.fst = E'.map Prod.fst →
      winner E P c = winner E' P c := by
    intro V E E' hE
    have hc : ∀ i, Covers E P c i ↔ Covers E' P c i := by
      intro i
      have hi : (E[i - 1]?).map Prod.fst = (E'[i - 1]?).map Prod.fst := by
        rw [← List.getElem?_map, ← List.getElem?_map, hE]
      unfold Covers
      constructor
      · rintro ⟨h1, e, he, hc⟩
        rw [he] at hi
        obtain ⟨e', he', hee⟩ := Option.map_eq_some_iff.1 hi.symm
        exact ⟨h1, e', he', by rw [hee]; exact hc.1, hc.2⟩
      · rintro ⟨h1, e, he, hc⟩
        rw [he] at hi
        obtain ⟨e', he', hee⟩ := Option.map_eq_some_iff.1 hi
        exact ⟨h1, e', he', by rw [hee]; exact hc.1, hc.2⟩
    rcases winner_cases E P c with h0 | ⟨w, h0⟩
    · rw [h0, eq_comm, winner_eq_bot]
      exact fun i hi => winner_eq_bot.1 h0 i ((hc i).2 hi)
    · rw [h0, eq_comm, winner_eq_coe]
      obtain ⟨h1, h2⟩ := winner_eq_coe.1 h0
      exact ⟨(hc w).1 h1, fun j hj => h2 j ((hc j).2 hj)⟩
  have hflat : ∀ k', SameAt c (flat (A ++ (S, ch₁ ++ (k, ⟨a, ⊤⟩, u) :: ch₂) :: B) P k')
      (flat (A ++ (S, ch₁ ++ (k, Scope.line, u) :: ch₂) :: B) P k') := by
    intro k'
    unfold SameAt
    simp only [flat, List.flatMap_append, List.flatMap_cons, covering_append]
    rw [segment_wrapper P S k k' a u ch₁ ch₂ c h]
  have hbot : ∀ k', (winner (flat (A ++ (S, ch₁ ++ (k, ⟨a, ⊤⟩, u) :: ch₂) :: B) P k') P c = ⊥ ↔
      winner (flat (A ++ (S, ch₁ ++ (k, Scope.line, u) :: ch₂) :: B) P k') P c = ⊥) := by
    intro k'
    by_cases hP : c ∈ P
    · exact ((hflat k').winner (P := P)).1
    · simp [winner_of_not_mem hP]
  unfold blockRead
  rw [hw _ _ (A ++ (S, ch₁ ++ (k, Scope.line, u) :: ch₂) :: B) (by simp)]
  split_ifs
  · rfl
  · congr 1
    funext k'
    by_cases h0 : winner (flat (A ++ (S, ch₁ ++ (k, ⟨a, ⊤⟩, u) :: ch₂) :: B) P k') P c = ⊥
    · rw [if_pos h0, if_pos ((hbot k').1 h0)]
    · rw [if_neg h0, if_neg (fun h' => h0 ((hbot k').2 h')), hR _ _ c (hflat k')]

end Wrapper

/-- **Wrapper, needed.** Inside `[xₜ ⇒ xₜ + 2ₜ]` with `x = 0`, `velocity(xₜ + 1ₜ, falling)` gives
`{}` at `x + 0.5`, and `velocity: falling` gives `{ velocity: falling }`. -/
theorem wrapper_needed {W X : Type*} (falling : W) (R : Body W → Scope → QBar → X) :
    (∃ m, blockRead R [(⟨ofRat 0, ofRat 2⟩, [("velocity", ⟨ofRat 1, ⊤⟩, falling)])]
        Scope.line (ofRat (1 / 2)) = some m ∧ m "velocity" = none) ∧
    (∃ m, blockRead R [(⟨ofRat 0, ofRat 2⟩, [("velocity", Scope.line, falling)])]
        Scope.line (ofRat (1 / 2)) = some m ∧ m "velocity" ≠ none) := by
  let c := ofRat (1 / 2)
  let long : Body (Block String W) :=
    [(⟨ofRat 0, ofRat 2⟩, [("velocity", ⟨ofRat 1, ⊤⟩, falling)])]
  let short : Body (Block String W) :=
    [(⟨ofRat 0, ofRat 2⟩, [("velocity", Scope.line, falling)])]
  change (∃ m, blockRead R long Scope.line c = some m ∧ m "velocity" = none) ∧
    (∃ m, blockRead R short Scope.line c = some m ∧ m "velocity" ≠ none)
  have hl : winner long Scope.line c = (1 : ℕ) := by
    simp [winner_singleton, long, c, half_joined]
  have hs : winner short Scope.line c = (1 : ℕ) := by
    simp [winner_singleton, short, c, half_joined]
  have hkl : winner (flat long Scope.line "velocity") Scope.line c = ⊥ := by
    simp [flat, segment, long, c, winner_singleton, half_before_one]
  have hks : winner (flat short Scope.line "velocity") Scope.line c = (1 : ℕ) := by
    simp [flat, segment, short, c, winner_singleton, half_joined]
  have hne : ((1 : ℕ) : WithBot ℕ) ≠ ⊥ := WithBot.coe_ne_bot
  constructor
  · rw [blockRead, hl, ite_eq_right hne]
    refine ⟨_, rfl, ?_⟩
    exact ite_eq_left hkl
  · rw [blockRead, hs, ite_eq_right hne]
    refine ⟨_, rfl, ?_⟩
    simp [hks]

/-! ## The merge -/

/-- `NoProg N e`: `e` uses no `progress`, and calls with inputs only streams in `N`. -/
inductive NoProg (N : Name → Prop) : Expr → Prop
  | lit (r : Res) : NoProg N (.lit r)
  | coord : NoProg N .coord
  | op (f : List Res → Res) (as : List Expr) : (∀ e ∈ as, NoProg N e) → NoProg N (.op f as)
  | read (s : Name) (e : Expr) : NoProg N e → NoProg N (.read s e)
  | call (s : Name) (as : List Expr) : N s → (∀ e ∈ as, NoProg N e) → NoProg N (.call s as)

mutual
/-- Without `progress`, evaluation does not see the clipped scope. -/
theorem evalE_noProg {N : Name → Prop} {fr fr' : Frame} (hc : fr.c = fr'.c) :
    ∀ (e : Expr) (o : Req → Res), NoProg N e →
      evalE o fr e = evalE o fr' e ∧ reqsE o fr e = reqsE o fr' e
  | .lit _, _, _ => by simp [evalE, reqsE]
  | .coord, _, _ => by simp [evalE, reqsE, hc]
  | .progress, _, h => by cases h
  | .op f as, o, h => by
    cases h with
    | op _ _ h =>
      have := evalL_noProg hc as o h
      simp [evalE, reqsE, this.1, this.2]
  | .read s e, o, h => by
    cases h with
    | read _ _ h =>
      have := evalE_noProg hc e o h
      simp [evalE, reqsE, this.1, this.2]
  | .call s as, o, h => by
    cases h with
    | call _ _ _ h =>
      have := evalL_noProg hc as o h
      simp [evalE, reqsE, this.1, this.2, hc]
/-- `evalE_noProg` for lists. -/
theorem evalL_noProg {N : Name → Prop} {fr fr' : Frame} (hc : fr.c = fr'.c) :
    ∀ (es : List Expr) (o : Req → Res), (∀ e ∈ es, NoProg N e) →
      evalL o fr es = evalL o fr' es ∧ reqsL o fr es = reqsL o fr' es
  | [], _, _ => by simp [evalL, reqsL]
  | e :: es, o, h => by
    have h1 := evalE_noProg hc e o (h e (by simp))
    have h2 := evalL_noProg hc es o fun e he => h e (by simp [he])
    simp [evalL, reqsL, h1.1, h1.2, h2.1, h2.2]
end

mutual
/-- A call with inputs is made at the current coordinate, to a stream in `N`. -/
theorem reqsE_inherit {N : Name → Prop} {fr : Frame} :
    ∀ (e : Expr) (o : Req → Res), NoProg N e →
      ∀ rq ∈ reqsE o fr e, rq.inherit = true → rq.c = fr.c ∧ N rq.s
  | .lit _, _, _ => by simp [reqsE]
  | .coord, _, _ => by simp [reqsE]
  | .progress, _, h => by cases h
  | .op f as, o, h => by
    cases h with
    | op _ _ h =>
      simp only [reqsE]
      exact reqsL_inherit as o h
  | .read s e, o, h => by
    cases h with
    | read _ _ h =>
      intro rq hrq hi
      simp only [reqsE, List.mem_append] at hrq
      rcases hrq with hrq | hrq
      · exact reqsE_inherit e o h rq hrq hi
      · revert hrq
        split
        · intro hrq
          simp only [List.mem_singleton] at hrq
          subst hrq
          simp at hi
        · simp
  | .call s as, o, h => by
    cases h with
    | call _ _ hs h =>
      intro rq hrq hi
      simp only [reqsE, List.mem_append] at hrq
      rcases hrq with hrq | hrq
      · exact reqsL_inherit as o h rq hrq hi
      · split at hrq
        · simp at hrq
        · simp only [List.mem_singleton] at hrq
          subst hrq
          exact ⟨rfl, hs⟩
/-- `reqsE_inherit` for lists. -/
theorem reqsL_inherit {N : Name → Prop} {fr : Frame} :
    ∀ (es : List Expr) (o : Req → Res), (∀ e ∈ es, NoProg N e) →
      ∀ rq ∈ reqsL o fr es, rq.inherit = true → rq.c = fr.c ∧ N rq.s
  | [], _, _ => by simp [reqsL]
  | e :: es, o, h => by
    intro rq hrq hi
    simp only [reqsL, List.mem_append] at hrq
    rcases hrq with hrq | hrq
    · exact reqsE_inherit e o (h e (by simp)) rq hrq hi
    · exact reqsL_inherit es o (fun e he => h e (by simp [he])) rq hrq hi
end

section MergeWinners

variable {V : Type*}

/-- The four ways a coordinate `d` can fall, against the pair `[a ⇒ b], [b ⇒ c]` and the merged
`[a ⇒ c]`, with the winners in both bodies. -/
theorem merge_cases (A B : Body V) {a b c : QBar} (u : V) (hab : a ≤ b) (hbc : b ≤ c)
    {P : Scope} {d : QBar} (hd : d ∈ P) :
    (∃ j : ℕ, winner B P d = j ∧
        winner (A ++ (⟨a, b⟩, u) :: (⟨b, c⟩, u) :: B) P d = (A.length + 2 + j : ℕ) ∧
        winner (A ++ (⟨a, c⟩, u) :: B) P d = (A.length + 1 + j : ℕ)) ∨
    (winner B P d = ⊥ ∧ d ∈ (⟨b, c⟩ : Scope) ∧
        winner (A ++ (⟨a, b⟩, u) :: (⟨b, c⟩, u) :: B) P d = (A.length + 2 : ℕ) ∧
        winner (A ++ (⟨a, c⟩, u) :: B) P d = (A.length + 1 : ℕ)) ∨
    (winner B P d = ⊥ ∧ d ∈ (⟨a, b⟩ : Scope) ∧
        winner (A ++ (⟨a, b⟩, u) :: (⟨b, c⟩, u) :: B) P d = (A.length + 1 : ℕ) ∧
        winner (A ++ (⟨a, c⟩, u) :: B) P d = (A.length + 1 : ℕ)) ∨
    (winner B P d = ⊥ ∧ d ∉ (⟨a, c⟩ : Scope) ∧
        winner (A ++ (⟨a, b⟩, u) :: (⟨b, c⟩, u) :: B) P d = winner A P d ∧
        winner (A ++ (⟨a, c⟩, u) :: B) P d = winner A P d) := by
  rcases winner_cases B P d with hB | ⟨j, hB⟩
  · by_cases h2 : d ∈ (⟨b, c⟩ : Scope)
    · have hy : winner ((⟨b, c⟩, u) :: B : Body V) P d = ((1 : ℕ) : WithBot ℕ) := by
        rw [winner_cons, hB]; exact if_pos ⟨h2, hd⟩
      have hx : winner ((⟨a, b⟩, u) :: (⟨b, c⟩, u) :: B : Body V) P d = ((2 : ℕ) : WithBot ℕ) := by
        rw [winner_cons, hy]; rfl
      have hz : winner ((⟨a, c⟩, u) :: B : Body V) P d = ((1 : ℕ) : WithBot ℕ) := by
        rw [winner_cons, hB]
        exact if_pos ⟨⟨hab.trans h2.1, h2.2⟩, hd⟩
      exact Or.inr (Or.inl ⟨hB, h2, winner_append_of_coe hx, winner_append_of_coe hz⟩)
    · by_cases h1 : d ∈ (⟨a, b⟩ : Scope)
      · have hy : winner ((⟨b, c⟩, u) :: B : Body V) P d = ⊥ := by
          rw [winner_cons, hB]; exact if_neg fun h => h2 h.1
        have hx : winner ((⟨a, b⟩, u) :: (⟨b, c⟩, u) :: B : Body V) P d =
            ((1 : ℕ) : WithBot ℕ) := by
          rw [winner_cons, hy]; exact if_pos ⟨h1, hd⟩
        have hz : winner ((⟨a, c⟩, u) :: B : Body V) P d = ((1 : ℕ) : WithBot ℕ) := by
          rw [winner_cons, hB]
          exact if_pos ⟨⟨h1.1, h1.2.trans hbc⟩, hd⟩
        exact Or.inr (Or.inr (Or.inl ⟨hB, h1, winner_append_of_coe hx, winner_append_of_coe hz⟩))
      · have h3 : d ∉ (⟨a, c⟩ : Scope) := by
          rintro ⟨hl, hh⟩
          rcases le_total d b with hdb | hdb
          · exact h1 ⟨hl, hdb⟩
          · exact h2 ⟨hdb, hh⟩
        have hy : winner ((⟨b, c⟩, u) :: B : Body V) P d = ⊥ := by
          rw [winner_cons, hB]; exact if_neg fun h => h2 h.1
        have hx : winner ((⟨a, b⟩, u) :: (⟨b, c⟩, u) :: B : Body V) P d = ⊥ := by
          rw [winner_cons, hy]; exact if_neg fun h => h1 h.1
        have hz : winner ((⟨a, c⟩, u) :: B : Body V) P d = ⊥ := by
          rw [winner_cons, hB]; exact if_neg fun h => h3 h.1
        exact Or.inr (Or.inr (Or.inr ⟨hB, h3, winner_append_of_bot hx, winner_append_of_bot hz⟩))
  · have hy : winner ((⟨b, c⟩, u) :: B : Body V) P d = ((j + 1 : ℕ) : WithBot ℕ) := by
      rw [winner_cons, hB]; rfl
    have hx : winner ((⟨a, b⟩, u) :: (⟨b, c⟩, u) :: B : Body V) P d =
        ((j + 1 + 1 : ℕ) : WithBot ℕ) := by
      rw [winner_cons, hy]; rfl
    have hz : winner ((⟨a, c⟩, u) :: B : Body V) P d = ((j + 1 : ℕ) : WithBot ℕ) := by
      rw [winner_cons, hB]; rfl
    refine Or.inl ⟨j, hB, ?_, ?_⟩
    · rw [winner_append_of_coe (w := j + 1 + 1) hx]
      exact congrArg (fun n : ℕ => (n : WithBot ℕ))
        (show A.length + (j + 1 + 1) = A.length + 2 + j by omega)
    · rw [winner_append_of_coe (w := j + 1) hz]
      exact congrArg (fun n : ℕ => (n : WithBot ℕ))
        (show A.length + (j + 1) = A.length + 1 + j by omega)

end MergeWinners

/-- A program and its merge: in every body of `s`, entries `[a ⇒ b] : v` and `[b ⇒ c] : v`
after `A` and before `B` become one entry `[a ⇒ c] : v`. -/
structure Merge where
  p : Prog
  p' : Prog
  s : Name
  A : List Res → Body Expr
  B : List Res → Body Expr
  a : List Res → QBar
  b : List Res → QBar
  c : List Res → QBar
  v : List Res → Expr
  hp : ∀ args, p s args = A args ++ (⟨a args, b args⟩, v args) :: (⟨b args, c args⟩, v args) :: B args
  hp' : ∀ args, p' s args = A args ++ (⟨a args, c args⟩, v args) :: B args
  hother : ∀ t, t ≠ s → p' t = p t

namespace Merge

variable (M : Merge) (N : Name → Prop)

/-- Visible bodies of the same read in the two programs: equal, or the pair against the
merged entry, followed by the same entries. -/
def BodyRel (t : Name) (args : List Res) (E E' : Body Expr) : Prop :=
  E = E' ∨ (t = M.s ∧ ∃ T, E = M.A args ++ (⟨M.a args, M.b args⟩, M.v args) ::
    (⟨M.b args, M.c args⟩, M.v args) :: T ∧ E' = M.A args ++ (⟨M.a args, M.c args⟩, M.v args) :: T)

/-- Related reads: the same stream, inputs and coordinate; the same parent, or two parents
that both contain the coordinate when the stream is in `N`; related visible bodies. -/
def Rel (q q' : Query) : Prop :=
  q'.s = q.s ∧ q'.args = q.args ∧ q'.c = q.c ∧ (q'.P = q.P ∨ (N q.s ∧ q.c ∈ q.P ∧ q.c ∈ q'.P)) ∧
    M.BodyRel q.s q.args (q.body M.p) (q'.body M.p')

variable {M N}

theorem Rel.mem_iff {q q' : Query} (h : M.Rel N q q') : q.c ∈ q.P ↔ q'.c ∈ q'.P := by
  obtain ⟨-, -, hc, hP, -⟩ := h
  rw [hc]
  rcases hP with hP | ⟨-, h1, h2⟩
  · rw [hP]
  · exact ⟨fun _ => h2, fun _ => h1⟩

theorem bodyRel_full {t : Name} {args : List Res} : M.BodyRel t args (M.p t args) (M.p' t args) := by
  by_cases ht : t = M.s
  · subst ht
    exact Or.inr ⟨rfl, M.B args, M.hp args, M.hp' args⟩
  · exact Or.inl (by rw [M.hother t ht])

/-- The step shared by both directions: two frames of related reads, evaluating the same value
`v₀` at the same coordinate, give the same value and requests, and related reads below. -/
theorem step {q q' : Query} {w w' : ℕ} {S S' : Scope} {v₀ : Expr} (o : Req → Res)
    (hs : q'.s = q.s) (ha : q'.args = q.args) (hc : q'.c = q.c)
    (hclip : S'.inter q'.P = S.inter q.P ∨
      (NoProg N v₀ ∧ q.c ∈ S.inter q.P ∧ q.c ∈ S'.inter q'.P))
    (hpre : (∃ rq ∈ reqsE o (q.frame w S) v₀, (q.frame w S).IsSame rq) →
      M.BodyRel q.s q.args ((M.p q.s q.args).take (w - 1)) ((M.p' q.s q.args).take (w' - 1))) :
    evalE o (q'.frame w' S') v₀ = evalE o (q.frame w S) v₀ ∧
      reqsE o (q'.frame w' S') v₀ = reqsE o (q.frame w S) v₀ ∧
      ∀ rq ∈ reqsE o (q.frame w S) v₀,
        M.Rel N ((q.frame w S).query rq) ((q'.frame w' S').query rq) := by
  have hev : evalE o (q'.frame w' S') v₀ = evalE o (q.frame w S) v₀ ∧
      reqsE o (q'.frame w' S') v₀ = reqsE o (q.frame w S) v₀ := by
    rcases hclip with hclip | ⟨hnp, -, -⟩
    · exact evalE_frame (by simp [Query.frame, hc]) (by simp [Query.frame, hclip]) v₀ o
    · exact evalE_noProg (by simp [Query.frame, hc]) v₀ o hnp
  refine ⟨hev.1, hev.2, fun rq hrq => ?_⟩
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · simp only [Frame.query, Query.frame]
    by_cases hi : rq.inherit = true
    · simp only [hi, ↓reduceIte]
      rcases hclip with hclip | ⟨hnp, h1, h2⟩
      · exact Or.inl hclip
      · obtain ⟨hrc, hN⟩ := reqsE_inherit v₀ o hnp rq hrq hi
        simp only [Query.frame] at hrc
        exact Or.inr ⟨hN, by rw [hrc]; exact h1, by rw [hrc]; exact h2⟩
    · simp [hi]
  · have hsame : (q.frame w S).IsSame rq ↔ (q'.frame w' S').IsSame rq := by
      simp [Frame.IsSame, Query.frame, hs, ha, hc]
    by_cases h : (q.frame w S).IsSame rq
    · rw [Frame.query_body_same h, Frame.query_body_same (hsame.1 h)]
      have := hpre ⟨rq, hrq, h⟩
      obtain ⟨h1, h2, -⟩ := h
      simp only [Query.frame] at h1 h2
      simpa [Frame.query, Query.frame, h1, h2, hs, ha] using this
    · rw [Frame.query_body_other h, Frame.query_body_other (fun h' => h (hsame.2 h'))]
      exact bodyRel_full

/-- The two entries are adjacent: `a ≤ b ≤ c`. -/
def Adjacent (M : Merge) : Prop := ∀ args, M.a args ≤ M.b args ∧ M.b args ≤ M.c args

/-- `v` uses no `progress`, directly or through a call with inputs: every value of a stream in
`N` uses no `progress` and calls with inputs only streams in `N`, and so does `v`. -/
def NoProgress (M : Merge) (N : Name → Prop) : Prop :=
  (∀ t, N t → ∀ args, ∀ e ∈ M.p t args, NoProg N e.2) ∧ ∀ args, NoProg N (M.v args)

/-- `v` makes no read of its own stream, with its own inputs, at the coordinate it is evaluated
at, for any coordinate of `[a, c]` and any readings of its other reads. -/
def NoSelfRead (M : Merge) : Prop :=
  ∀ args (o : Req → Res) (fr : Frame), fr.s = M.s → fr.args = args →
    fr.c ∈ (⟨M.a args, M.c args⟩ : Scope) → ∀ rq ∈ reqsE o fr (M.v args), ¬ fr.IsSame rq

/-- The conditions of the merge. -/
structure Conditions (M : Merge) (N : Name → Prop) : Prop where
  adj : M.Adjacent
  prog : M.NoProgress N
  self : M.NoSelfRead

theorem getElem?_len_add {α : Type*} (A l : List α) (k : ℕ) :
    (A ++ l)[A.length + k]? = l[k]? := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem take_len_add {α : Type*} (A l : List α) (k : ℕ) :
    (A ++ l).take (A.length + k) = A ++ l.take k := by
  rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

/-- The winners of related bodies at a coordinate inside the parent: both exist or neither
does, and they are the same entry with related prefixes, or one of the pair against the
merged entry, both holding `v`. -/
theorem BodyRel.winners (hC : M.Conditions N) {t : Name} {args : List Res} {E E' : Body Expr}
    (h : M.BodyRel t args E E') {P : Scope} {d : QBar} (hd : d ∈ P) :
    (winner E P d = ⊥ ↔ winner E' P d = ⊥) ∧
    ∀ w w' : ℕ, winner E P d = w → winner E' P d = w' →
      (E[w - 1]? = E'[w' - 1]? ∧ M.BodyRel t args (E.take (w - 1)) (E'.take (w' - 1))) ∨
      (t = M.s ∧ d ∈ (⟨M.a args, M.c args⟩ : Scope) ∧
        (∃ S, E[w - 1]? = some (S, M.v args)) ∧ ∃ S', E'[w' - 1]? = some (S', M.v args)) := by
  rcases h with rfl | ⟨rfl, T, rfl, rfl⟩
  · refine ⟨Iff.rfl, fun w w' hw hw' => ?_⟩
    obtain rfl : w = w' := WithBot.coe_inj.1 (hw.symm.trans hw')
    exact Or.inl ⟨rfl, Or.inl rfl⟩
  have hab := (hC.adj args).1
  have hbc := (hC.adj args).2
  rcases merge_cases (M.A args) T (M.v args) hab hbc hd with
    ⟨j, hT, h1, h2⟩ | ⟨-, hm, h1, h2⟩ | ⟨-, hm, h1, h2⟩ | ⟨-, -, h1, h2⟩
  · refine ⟨by rw [h1, h2]; simp, fun w w' hw hw' => Or.inl ?_⟩
    rw [h1] at hw
    rw [h2] at hw'
    obtain rfl : (M.A args).length + 2 + j = w := WithBot.coe_inj.1 hw
    obtain rfl : (M.A args).length + 1 + j = w' := WithBot.coe_inj.1 hw'
    have hj := (winner_entry (w := j) hT).1
    rw [show (M.A args).length + 2 + j - 1 = (M.A args).length + (j - 1 + 1 + 1) by omega,
      show (M.A args).length + 1 + j - 1 = (M.A args).length + (j - 1 + 1) by omega,
      getElem?_len_add, getElem?_len_add, take_len_add, take_len_add]
    refine ⟨by simp, Or.inr ⟨rfl, T.take (j - 1), ?_, ?_⟩⟩
    · rw [List.take_succ_cons, List.take_succ_cons]
    · rw [List.take_succ_cons]
  · refine ⟨by rw [h1, h2]; simp, fun w w' hw hw' =>
      Or.inr ⟨rfl, ⟨hab.trans hm.1, hm.2⟩, ⟨⟨M.b args, M.c args⟩, ?_⟩, ⟨⟨M.a args, M.c args⟩, ?_⟩⟩⟩
    · rw [h1] at hw
      obtain rfl : (M.A args).length + 2 = w := WithBot.coe_inj.1 hw
      rw [show (M.A args).length + 2 - 1 = (M.A args).length + 1 by omega, getElem?_len_add]
      rfl
    · rw [h2] at hw'
      obtain rfl : (M.A args).length + 1 = w' := WithBot.coe_inj.1 hw'
      rw [show (M.A args).length + 1 - 1 = (M.A args).length + 0 by omega, getElem?_len_add]
      rfl
  · refine ⟨by rw [h1, h2], fun w w' hw hw' =>
      Or.inr ⟨rfl, ⟨hm.1, hm.2.trans hbc⟩, ⟨⟨M.a args, M.b args⟩, ?_⟩, ⟨⟨M.a args, M.c args⟩, ?_⟩⟩⟩
    · rw [h1] at hw
      obtain rfl : (M.A args).length + 1 = w := WithBot.coe_inj.1 hw
      rw [show (M.A args).length + 1 - 1 = (M.A args).length + 0 by omega, getElem?_len_add]
      rfl
    · rw [h2] at hw'
      obtain rfl : (M.A args).length + 1 = w' := WithBot.coe_inj.1 hw'
      rw [show (M.A args).length + 1 - 1 = (M.A args).length + 0 by omega, getElem?_len_add]
      rfl
  · refine ⟨by rw [h1, h2], fun w w' hw hw' => Or.inl ?_⟩
    rw [h1] at hw
    rw [h2, hw] at hw'
    obtain rfl : w = w' := WithBot.coe_inj.1 hw'
    have hl := (winner_entry (w := w) hw).2.1
    have h1' := (winner_entry (w := w) hw).1
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
      List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
    exact ⟨rfl, Or.inl rfl⟩

theorem Rel.mem_iff' {q q' : Query} (h : M.Rel N q q') : q.c ∈ q.P ↔ q.c ∈ q'.P := by
  have := h.mem_iff
  rwa [h.2.2.1] at this

/-- Related reads both have a winner, or neither does. -/
theorem Rel.winner_bot (hC : M.Conditions N) {q q' : Query} (hq : M.Rel N q q') :
    winner (q.body M.p) q.P q.c = ⊥ ↔ winner (q'.body M.p') q'.P q'.c = ⊥ := by
  have hm := hq.mem_iff'
  obtain ⟨-, -, hc, -, hb⟩ := hq
  rw [hc]
  by_cases hd : q.c ∈ q.P
  · rw [← winner_congr_P hm]
    exact (hb.winners hC hd).1
  · rw [winner_of_not_mem hd, winner_of_not_mem (fun h => hd (hm.2 h))]

/-- The winning entries of related reads hold the same value, which reads the same in their two
frames and leads to related reads. -/
theorem Rel.entries (hC : M.Conditions N) {q q' : Query} (hq : M.Rel N q q') {w w' : ℕ}
    (hw : winner (q.body M.p) q.P q.c = w) (hw' : winner (q'.body M.p') q'.P q'.c = w') :
    ∃ S S' v₀, (q.body M.p)[w - 1]? = some (S, v₀) ∧ (q'.body M.p')[w' - 1]? = some (S', v₀) ∧
      ∀ o : Req → Res, evalE o (q'.frame w' S') v₀ = evalE o (q.frame w S) v₀ ∧
        reqsE o (q'.frame w' S') v₀ = reqsE o (q.frame w S) v₀ ∧
        ∀ rq ∈ reqsE o (q.frame w S) v₀,
          M.Rel N ((q.frame w S).query rq) ((q'.frame w' S').query rq) := by
  have hm := hq.mem_iff'
  obtain ⟨hs, ha, hc, hP, hb⟩ := hq
  have hd : q.c ∈ q.P := winner_mem hw
  rw [hc, ← winner_congr_P hm] at hw'
  have hl := (winner_entry (w := w) hw).2.1
  have hl' := (winner_entry (w := w') hw').2.1
  rcases (hb.winners hC hd).2 w w' hw hw' with ⟨he, hpre⟩ | ⟨hts, hdac, ⟨S, hS⟩, ⟨S', hS'⟩⟩
  · obtain ⟨-, -, ⟨S, v₀⟩, he0, hcS, -⟩ := winner_entry (w := w) hw
    refine ⟨S, S, v₀, he0, he ▸ he0, fun o => step o hs ha hc ?_ fun _ => ?_⟩
    · rcases hP with hP | ⟨hN, h1, h2⟩
      · left
        rw [hP]
      · exact Or.inr ⟨hC.prog.1 _ hN _ _ (Query.mem_body (List.mem_of_getElem? he0)),
          Scope.mem_inter.2 ⟨hcS, h1⟩, Scope.mem_inter.2 ⟨hcS, h2⟩⟩
    · rw [Query.body_take hl, Query.body_take hl', hs, ha] at hpre
      exact hpre
  · obtain ⟨-, -, e, he, hce, -⟩ := winner_entry (w := w) hw
    rw [hS, Option.some.injEq] at he
    subst he
    obtain ⟨-, -, e', he', hce', -⟩ := winner_entry (w := w') hw'
    rw [hS', Option.some.injEq] at he'
    subst he'
    refine ⟨S, S', M.v q.args, hS, hS', fun o => step o hs ha hc
      (Or.inr ⟨hC.prog.2 _, Scope.mem_inter.2 ⟨hce, hd⟩, Scope.mem_inter.2 ⟨hce', hm.1 hd⟩⟩) ?_⟩
    rintro ⟨rq, hrq, hsame⟩
    exact absurd hsame (hC.self q.args o (q.frame w S) hts rfl hdac rq hrq)

/-- **Merge, forward.** A reading of the long form is a reading of the merge. -/
theorem merge_forward (hC : M.Conditions N) {q q' : Query} (hq : M.Rel N q q') {r : Res}
    (h : Reads M.p q r) : Reads M.p' q' r := by
  refine Read.sim (M.Rel N) (fun q q' hq h => (Rel.winner_bot hC hq).1 h) ?_ h hq
  intro q q' w S v o hq hw hv _
  rcases winner_cases (q'.body M.p') q'.P q'.c with h0 | ⟨w', hw'⟩
  · exact absurd ((Rel.winner_bot hC hq).2 h0) (by rw [hw]; simp)
  obtain ⟨S₀, S', v₀, h1, h2, hst⟩ := Rel.entries hC hq hw hw'
  rw [hv, Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨he, hr, hrel⟩ := hst o
  exact ⟨w', S', hw', h2, he, hr, fun rq hrq => ⟨trivial, hrel rq hrq⟩⟩

/-- **Merge, backward.** A reading of the merge is a reading of the long form. -/
theorem merge_backward (hC : M.Conditions N) {q q' : Query} (hq : M.Rel N q q') {r : Res}
    (h : Reads M.p' q' r) : Reads M.p q r := by
  refine Read.sim (fun q' q => M.Rel N q q') (fun q' q hq h => (Rel.winner_bot hC hq).2 h) ?_ h hq
  intro q' q w' S' v o hq hw' hv' _
  have hq : M.Rel N q q' := hq
  rcases winner_cases (q.body M.p) q.P q.c with h0 | ⟨w, hw⟩
  · exact absurd ((Rel.winner_bot hC hq).1 h0) (by rw [hw']; simp)
  obtain ⟨S, S₀, v₀, h1, h2, hst⟩ := Rel.entries hC hq hw hw'
  rw [hv', Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨he, hr, hrel⟩ := hst o
  refine ⟨w, S, hw, h1, he.symm, hr.symm, fun rq hrq => ⟨trivial, ?_⟩⟩
  exact hrel rq (by rw [← hr]; exact hrq)

/-- **Merge.** Under its conditions, the merge changes no reading: every read of every stream,
at every coordinate, finishes with the same reading in the long form and in the merge. -/
theorem merge_reads_iff (hC : M.Conditions N) (s : Name) (args : List Res) (c : QBar) (r : Res) :
    Reads M.p (Query.top s args c) r ↔ Reads M.p' (Query.top s args c) r := by
  have hq : M.Rel N (Query.top s args c) (Query.top s args c) :=
    ⟨rfl, rfl, rfl, Or.inl rfl, bodyRel_full⟩
  exact ⟨fun h => merge_forward hC hq h, fun h => merge_backward hC hq h⟩

end Merge

/-! ## Each merge condition is needed

Each counterexample is a `Merge` that meets every condition but one and reads differently from
its merge at one coordinate. A read has at most one reading (`Read.det`), so the merge changes
the reading there. -/

section Needed

private theorem winner_first {V : Type*} {x y : Scope × V} {P : Scope} {c : QBar}
    (hx : c ∈ x.1) (hy : c ∉ y.1) (hp : c ∈ P) :
    winner [x, y] P c = (1 : ℕ) := by
  rw [winner_cons, winner_singleton, ite_eq_right (fun h => hy h.1)]
  exact ite_eq_left ⟨hx, hp⟩

private theorem half_pair_winner (v : Expr) :
    winner [(⟨ofRat 0, ofRat 1⟩, v), (⟨ofRat 1, ofRat 2⟩, v)] Scope.line (ofRat (1 / 2)) =
      (1 : ℕ) := by
  simp only [one_div]
  exact winner_first half_first half_before_one (Scope.mem_line _)

/-- `x + y` on two readings. -/
def addF : List Res → Res
  | [x, y] => Res.add x y
  | _ => .err

/-- `a ⇒ b` at progress `p` (II.F): `a + (b − a) · p`. -/
def lerpF : List Res → Res
  | [a, b, p] => Res.add a (Res.mul (Res.sub b a) p)
  | _ => .err

/-- The transition `0 ⇒ 1`. -/
def trans01 : Expr := .op lerpF [.lit (.q 0), .lit (.q 1), .progress]

/-- Two programs finish the same top-level read with different readings. -/
def Differ (p p' : Prog) (s : Name) (c : QBar) : Prop :=
  ∃ r r', Reads p (Query.top s [] c) r ∧ Reads p' (Query.top s [] c) r' ∧ r ≠ r'

theorem Differ.not_iff {p p' : Prog} {s : Name} {c : QBar} (h : Differ p p' s c) :
    ¬ ∀ r, Reads p (Query.top s [] c) r ↔ Reads p' (Query.top s [] c) r := by
  obtain ⟨r, r', h1, h2, hne⟩ := h
  intro hiff
  exact hne (Read.det ((hiff r).1 h1) h2)

/-! ### A same-coordinate self-read -/

/-- `pair(t) + 1`. -/
def pairV : Expr := .op addF [.read "pair" .coord, .lit (.q 1)]

/-- `pair` and, under the same name, its merge `merged`. -/
def pairM : Merge where
  p := fun s _ => if s = "pair" then
    [(Scope.line, .lit (.q 7)), (⟨ofRat 0, ofRat 1⟩, pairV), (⟨ofRat 1, ofRat 2⟩, pairV)] else []
  p' := fun s _ => if s = "pair" then
    [(Scope.line, .lit (.q 7)), (⟨ofRat 0, ofRat 2⟩, pairV)] else []
  s := "pair"
  A := fun _ => [(Scope.line, .lit (.q 7))]
  B := fun _ => []
  a := fun _ => ofRat 0
  b := fun _ => ofRat 1
  c := fun _ => ofRat 2
  v := fun _ => pairV
  hp := fun _ => if_pos rfl
  hp' := fun _ => if_pos rfl
  hother := fun _ ht => funext fun _ => by simp only [if_neg ht]

/-- At 1, `pair` reads 9: line 4 reads line 3, which reads line 2. -/
theorem pair_at_one : Reads pairM.p (Query.top "pair" [] (ofRat 1)) (.q 9) := by
  have h1 : Reads pairM.p ⟨"pair", [], ofRat 1, Scope.line, some 1⟩ (.q 7) :=
    Reads.win (w := 1) (S := Scope.line) (v := .lit (.q 7)) (fun _ => .q 7)
      (by rw [winner_eq_winnerL]; rfl) (by simp [Query.body, pairM]) (by simp [reqsE])
      (by simp [evalE])
  have h2 : Reads pairM.p ⟨"pair", [], ofRat 1, Scope.line, some 2⟩ (.q 8) := by
    refine Reads.win (w := 2) (S := ⟨ofRat 0, ofRat 1⟩) (v := pairV) (fun _ => .q 7)
      (by rw [winner_eq_winnerL]; rfl) (by simp [Query.body, pairM]) ?_ ?_
    · intro rq hrq
      simp [pairV, reqsE, reqsL, evalE, Query.frame] at hrq
      subst hrq
      simpa [Frame.query, Query.frame] using h1
    · norm_num [pairV, evalE, evalL, addF]
  refine Reads.win (w := 3) (S := ⟨ofRat 1, ofRat 2⟩) (v := pairV) (fun _ => .q 8)
    (by rw [winner_eq_winnerL]; rfl) (by simp [Query.body, Query.top, pairM]) ?_ ?_
  · intro rq hrq
    simp [pairV, reqsE, reqsL, evalE, Query.frame, Query.top] at hrq
    subst hrq
    simpa [Frame.query, Query.frame, Query.top] using h2
  · norm_num [pairV, evalE, evalL, addF]

/-- At 1, `merged` reads 8. -/
theorem merged_at_one : Reads pairM.p' (Query.top "pair" [] (ofRat 1)) (.q 8) := by
  have h1 : Reads pairM.p' ⟨"pair", [], ofRat 1, Scope.line, some 1⟩ (.q 7) :=
    Reads.win (w := 1) (S := Scope.line) (v := .lit (.q 7)) (fun _ => .q 7)
      (by rw [winner_eq_winnerL]; rfl) (by simp [Query.body, pairM]) (by simp [reqsE])
      (by simp [evalE])
  refine Reads.win (w := 2) (S := ⟨ofRat 0, ofRat 2⟩) (v := pairV) (fun _ => .q 7)
    (by rw [winner_eq_winnerL]; rfl) (by simp [Query.body, Query.top, pairM]) ?_ ?_
  · intro rq hrq
    simp [pairV, reqsE, reqsL, evalE, Query.frame, Query.top] at hrq
    subst hrq
    simpa [Frame.query, Query.frame, Query.top] using h1
  · norm_num [pairV, evalE, evalL, addF]

/-- **The self-read condition is needed.** `pair` meets the other two conditions, but its
value reads its own stream at the same coordinate, and at 1 `pair` reads 9 while `merged`
reads 8. -/
theorem self_read_needed :
    pairM.Adjacent ∧ pairM.NoProgress (fun _ => False) ∧ ¬ pairM.NoSelfRead ∧
      Differ pairM.p pairM.p' "pair" (ofRat 1) := by
  refine ⟨fun _ => ⟨by norm_num [pairM, ofRat_le_ofRat], by norm_num [pairM, ofRat_le_ofRat]⟩,
    ⟨fun _ h => h.elim, fun _ => ?_⟩,
    fun h => ?_, ⟨_, _, pair_at_one, merged_at_one, by norm_num⟩⟩
  · refine NoProg.op _ _ fun e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact .read _ _ .coord
    · exact .lit _
  · refine h [] (fun _ => .q 7) ⟨"pair", [], ofRat 1, 3, ⟨ofRat 1, ofRat 2⟩⟩ rfl rfl
      (by norm_num [pairM, Scope.mem_def, ofRat_le_ofRat]) ⟨"pair", [], ofRat 1, false⟩
      (by simp [pairM, pairV, reqsE, reqsL, evalE]) ⟨rfl, rfl, rfl⟩

/-! ### `progress` -/

/-- `split` and, under the same name, its merge `joined`. -/
def splitM : Merge where
  p := fun s _ => if s = "split" then
    [(⟨ofRat 0, ofRat 1⟩, trans01), (⟨ofRat 1, ofRat 2⟩, trans01)] else []
  p' := fun s _ => if s = "split" then [(⟨ofRat 0, ofRat 2⟩, trans01)] else []
  s := "split"
  A := fun _ => []
  B := fun _ => []
  a := fun _ => ofRat 0
  b := fun _ => ofRat 1
  c := fun _ => ofRat 2
  v := fun _ => trans01
  hp := fun _ => if_pos rfl
  hp' := fun _ => if_pos rfl
  hother := fun _ ht => funext fun _ => by simp only [if_neg ht]

/-- At 0.5, `split` is halfway through a scope of 1. -/
theorem split_at_half : Reads splitM.p (Query.top "split" [] (ofRat (1 / 2))) (.q (1 / 2)) :=
  Reads.win (w := 1) (S := ⟨ofRat 0, ofRat 1⟩) (v := trans01) (fun _ => .err)
    (by simpa [Query.body, Query.top, splitM] using half_pair_winner trans01)
    (by simp [Query.body, Query.top, splitM])
    (by simp [trans01, reqsE, reqsL]) (by
      simp only [trans01, evalE, evalL, Query.frame, Query.top, Scope.inter_line]
      rw [progressAt_ofRat (l := 0) (h := 1) _ (by norm_num)]
      norm_num [lerpF])

/-- At 0.5, `joined` is a quarter of the way through a scope of 2. -/
theorem joined_at_half : Reads splitM.p' (Query.top "split" [] (ofRat (1 / 2))) (.q (1 / 4)) :=
  Reads.win (w := 1) (S := ⟨ofRat 0, ofRat 2⟩) (v := trans01) (fun _ => .err)
    (by simp [Query.body, Query.top, splitM, winner_singleton, half_joined])
    (by simp [Query.body, Query.top, splitM])
    (by simp [trans01, reqsE, reqsL]) (by
      simp only [trans01, evalE, evalL, Query.frame, Query.top, Scope.inter_line]
      rw [progressAt_ofRat (l := 0) (h := 2) _ (by norm_num)]
      norm_num [lerpF])

/-- **The `progress` condition is needed.** `split` meets the other two conditions, but at 0.5
it reads 0.5 while `joined` reads 0.25. -/
theorem progress_needed :
    splitM.Adjacent ∧ splitM.NoSelfRead ∧ (∀ N, ¬ splitM.NoProgress N) ∧
      Differ splitM.p splitM.p' "split" (ofRat (1 / 2)) := by
  refine ⟨fun _ => ⟨by norm_num [splitM, ofRat_le_ofRat], by norm_num [splitM, ofRat_le_ofRat]⟩,
    ?_, fun N h => ?_,
    ⟨_, _, split_at_half, joined_at_half, by norm_num⟩⟩
  · intro _ o fr _ _ _ rq hrq
    simp [splitM, trans01, reqsE, reqsL] at hrq
  · have h' : NoProg N trans01 := h.2 []
    unfold trans01 at h'
    cases h' with
    | op _ _ h' => exact nomatch h' .progress (by simp)

/-- `ramp(xₜ) { [xₜ ⇒] : 0 ⇒ 1 }`. -/
def rampBody : List Res → Body Expr
  | [.num x] => [(⟨x, ⊤⟩, trans01)]
  | _ => []

/-- `ramp(0ₜ)`: a call with inputs, so it passes the caller's clipped scope down. -/
def callV : Expr := .call "ramp" [.lit (.q 0)]

/-- `long() { [0ₜ ⇒ 1ₜ] : ramp(0ₜ), [1ₜ ⇒ 2ₜ] : ramp(0ₜ) }` and its merge
`[0ₜ ⇒ 2ₜ] : ramp(0ₜ)`. -/
def callM : Merge where
  p := fun s args => if s = "long" then
    [(⟨ofRat 0, ofRat 1⟩, callV), (⟨ofRat 1, ofRat 2⟩, callV)]
    else if s = "ramp" then rampBody args else []
  p' := fun s args => if s = "long" then [(⟨ofRat 0, ofRat 2⟩, callV)]
    else if s = "ramp" then rampBody args else []
  s := "long"
  A := fun _ => []
  B := fun _ => []
  a := fun _ => ofRat 0
  b := fun _ => ofRat 1
  c := fun _ => ofRat 2
  v := fun _ => callV
  hp := fun _ => if_pos rfl
  hp' := fun _ => if_pos rfl
  hother := fun _ ht => funext fun _ => by simp only [if_neg ht]

/-- At 0.5, `long` calls `ramp` inside `[0, 1]`, which is halfway through. -/
theorem long_at_half : Reads callM.p (Query.top "long" [] (ofRat (1 / 2))) (.q (1 / 2)) := by
  have h1 : Reads callM.p ⟨"ramp", [.q 0], ofRat (1 / 2), ⟨ofRat 0, ofRat 1⟩, none⟩ (.q (1 / 2)) :=
    Reads.win (w := 1) (S := ⟨ofRat 0, ⊤⟩) (v := trans01) (fun _ => .err)
      (by simp [Query.body, callM, rampBody, winner_singleton, half_from_zero, half_first])
      (by simp [Query.body, callM, rampBody])
      (by simp [trans01, reqsE, reqsL]) (by
        simp only [trans01, evalE, evalL, Query.frame]
        rw [show (⟨ofRat 0, ⊤⟩ : Scope).inter ⟨ofRat 0, ofRat 1⟩ = ⟨ofRat 0, ofRat 1⟩ by
          simp [Scope.inter, min_eq_right (le_top : ofRat 1 ≤ ⊤)]]
        rw [progressAt_ofRat (l := 0) (h := 1) _ (by norm_num)]
        norm_num [lerpF])
  refine Reads.win (w := 1) (S := ⟨ofRat 0, ofRat 1⟩) (v := callV) (fun _ => .q (1 / 2))
    (by simpa [Query.body, Query.top, callM] using half_pair_winner callV)
    (by simp [Query.body, Query.top, callM]) ?_ ?_
  · intro rq hrq
    simp [callV, reqsE, reqsL, evalE, evalL, Query.frame, Query.top] at hrq
    subst hrq
    simpa [Frame.query, Query.frame, Query.top] using h1
  · simp [callV, evalE, evalL]

/-- At 0.5, the merge calls `ramp` inside `[0, 2]`, which is a quarter of the way through. -/
theorem long_merged_at_half :
    Reads callM.p' (Query.top "long" [] (ofRat (1 / 2))) (.q (1 / 4)) := by
  have h1 : Reads callM.p' ⟨"ramp", [.q 0], ofRat (1 / 2), ⟨ofRat 0, ofRat 2⟩, none⟩ (.q (1 / 4)) :=
    Reads.win (w := 1) (S := ⟨ofRat 0, ⊤⟩) (v := trans01) (fun _ => .err)
      (by simp [Query.body, callM, rampBody, winner_singleton, half_from_zero, half_joined])
      (by simp [Query.body, callM, rampBody])
      (by simp [trans01, reqsE, reqsL]) (by
        simp only [trans01, evalE, evalL, Query.frame]
        rw [show (⟨ofRat 0, ⊤⟩ : Scope).inter ⟨ofRat 0, ofRat 2⟩ = ⟨ofRat 0, ofRat 2⟩ by
          simp [Scope.inter, min_eq_right (le_top : ofRat 2 ≤ ⊤)]]
        rw [progressAt_ofRat (l := 0) (h := 2) _ (by norm_num)]
        norm_num [lerpF])
  refine Reads.win (w := 1) (S := ⟨ofRat 0, ofRat 2⟩) (v := callV) (fun _ => .q (1 / 4))
    (by simp [Query.body, Query.top, callM, winner_singleton, half_joined])
    (by simp [Query.body, Query.top, callM]) ?_ ?_
  · intro rq hrq
    simp [callV, reqsE, reqsL, evalE, evalL, Query.frame, Query.top] at hrq
    subst hrq
    simpa [Frame.query, Query.frame, Query.top] using h1
  · simp [callV, evalE, evalL]

/-- **`progress` through a call.** `ramp(0ₜ)` contains no `progress` and no read of its own
stream, and the entries are adjacent, but `ramp` measures `progress` across the clipped scope
its caller passes down, so the merge changes the reading at 0.5 from 0.5 to 0.25. The
`progress` condition must therefore cover `progress` reached through calls with inputs, as
`NoProgress` does. -/
theorem progress_through_call :
    callM.Adjacent ∧ callM.NoSelfRead ∧ NoProg (fun _ => True) callV ∧
      Differ callM.p callM.p' "long" (ofRat (1 / 2)) := by
  refine ⟨fun _ => ⟨by norm_num [callM, ofRat_le_ofRat], by norm_num [callM, ofRat_le_ofRat]⟩, ?_, ?_,
    ⟨_, _, long_at_half, long_merged_at_half, by norm_num⟩⟩
  · intro _ o fr hs _ _ rq hrq hsame
    simp [callM, callV, reqsE, reqsL, evalE, evalL] at hrq
    subst hrq
    obtain ⟨h1, -, -⟩ := hsame
    rw [hs] at h1
    simp [callM] at h1
  · refine NoProg.call _ _ trivial fun e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact .lit _

/-! ### Adjacency -/

/-- Entries `[0ₜ ⇒ 2ₜ] : 5` and `[2ₜ ⇒ 1ₜ] : 5`, with the same value, where the end of the first
is the start of the second, and the would-be merge `[0ₜ ⇒ 1ₜ] : 5`. -/
def adjM : Merge where
  p := fun s _ => if s = "adj" then
    [(⟨ofRat 0, ofRat 2⟩, .lit (.q 5)), (⟨ofRat 2, ofRat 1⟩, .lit (.q 5))] else []
  p' := fun s _ => if s = "adj" then [(⟨ofRat 0, ofRat 1⟩, .lit (.q 5))] else []
  s := "adj"
  A := fun _ => []
  B := fun _ => []
  a := fun _ => ofRat 0
  b := fun _ => ofRat 2
  c := fun _ => ofRat 1
  v := fun _ => .lit (.q 5)
  hp := fun _ => if_pos rfl
  hp' := fun _ => if_pos rfl
  hother := fun _ ht => funext fun _ => by simp only [if_neg ht]

theorem adj_at : Reads adjM.p (Query.top "adj" [] (ofRat (3 / 2))) (.q 5) :=
  Reads.win (w := 1) (S := ⟨ofRat 0, ofRat 2⟩) (v := .lit (.q 5)) (fun _ => .err)
    (by
      have hx : ofRat (3 / 2) ∈ (⟨ofRat 0, ofRat 2⟩ : Scope) := mem_finite (by norm_num) (by norm_num)
      have hy : ofRat (3 / 2) ∉ (⟨ofRat 2, ofRat 1⟩ : Scope) :=
        fun h => (by norm_num : ¬ (2 : ℚ) ≤ 3 / 2) (ofRat_le_ofRat.1 h.1)
      simpa [Query.body, Query.top, adjM] using
        (winner_first (x := (_, Expr.lit (.q 5))) (y := (_, Expr.lit (.q 5))) hx hy (Scope.mem_line _)))
    (by simp [Query.body, Query.top, adjM]) (by simp [reqsE])
    (by simp [evalE])

theorem adj_merged_at : Reads adjM.p' (Query.top "adj" [] (ofRat (3 / 2))) .noval := by
  have h : ofRat (3 / 2) ∉ (⟨ofRat 0, ofRat 1⟩ : Scope) :=
    fun h => (by norm_num : ¬ (3 / 2 : ℚ) ≤ 1) (ofRat_le_ofRat.1 h.2)
  exact Read.gap (by simp [Query.body, Query.top, adjM, winner_singleton, h])

/-- **Adjacency must mean `a ≤ b ≤ c`.** With `a = 0`, `b = 2`, `c = 1` the first entry ends
where the second starts and the value uses neither `progress` nor any read, but the pair covers
`[0, 2]` and the merge only `[0, 1]`: at 1.5 the pair reads 5 and the merge has no value. -/
theorem adjacency_needed :
    adjM.NoProgress (fun _ => False) ∧ adjM.NoSelfRead ∧ ¬ adjM.Adjacent ∧
      Differ adjM.p adjM.p' "adj" (ofRat (3 / 2)) := by
  refine ⟨⟨fun _ h => h.elim, fun _ => .lit _⟩, ?_, fun h => ?_,
    ⟨_, _, adj_at, adj_merged_at, by simp⟩⟩
  · intro _ o fr _ _ _ rq hrq
    simp [adjM, reqsE] at hrq
  · have := (h []).2
    norm_num [adjM, ofRat_le_ofRat] at this

end Needed

end Isn
