import IsnProofs.OneWinner
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# VIII.G. Termination

**Claim.** Suppose no cycle of reads passes through more than one stream, and in every stream,
every self-read is either shifted, or made at the same coordinate from entry `w`, seeing only
the first `w - 1` entries. Then every read finishes. Every chain of nested self-reads has
length at most `(ρ(c) + 1)(n + 1)`, where `n` is the number of entries.

The hypotheses, as `Hyp`:

* **Streams.** A well-founded relation `Dep` on stream names, with every read of another
  stream going down `Dep`. For a program with finitely many streams this is exactly "no cycle
  of reads passes through more than one stream" (`wf_of_acyclic`).
* **Shifted self-reads.** `b s args` is the start of the recursive scope of the copy of `s` with
  inputs `args`. A self-read is *shifted* when it comes from an entry whose scope starts at
  `b`, from a finite `c = x` to a finite `c' = y`, and `y − b' ≤ x − b − δ`. Reading at
  `c − δ` and calling a copy whose recursive scope starts at `b + δ` are the two cases of the
  README. A step of at least `δ` is enough here; the README's step is exactly `δ`.
* **Same-coordinate self-reads** are `Frame.IsSame`: same stream, inputs and coordinate. The
  semantics then shows them only the entries before the winner.
* The condition is required of every oracle that answers each read the value makes with that
  read's reading, whenever it has one (`Truthful`). So a self-read may sit at a coordinate
  computed from the readings of other streams.

`b` and `c` must be finite. With `b = −∞` (`m_never`) or `c = +∞` (`x_never`) the README's
hypotheses hold but the read never finishes.

The memo claim ("the memo also bounds the number of distinct self-reads") is not mechanised:
the reference reader's memo keys are outside this model.
-/

namespace Isn

open Classical

/-! ## Hypotheses -/

/-- `o` answers every read that the value `v` makes in `fr` with that read's reading, whenever
it has one. -/
def Truthful (p : Prog) (fr : Frame) (v : Expr) (o : Req → Res) : Prop :=
  ∀ rq ∈ reqsE o fr v, ∀ r, Reads p (fr.query rq) r → o rq = r

/-- A shifted self-read of `q` from an entry with scope `S`: `S` starts at `b`, the coordinates
are finite, and the distance to the start shrinks by at least `δ`. -/
def Shifted (b : Name → List Res → ℚ) (δ : ℚ) (q : Query) (S : Scope) (rq : Req) : Prop :=
  ∃ x y : ℚ, q.c = QBar.ofRat x ∧ rq.c = QBar.ofRat y ∧ S.lo = QBar.ofRat (b q.s q.args) ∧
    y - b rq.s rq.args ≤ x - b q.s q.args - δ

/-- The hypotheses of VIII.G. -/
structure Hyp (p : Prog) (Dep : Name → Name → Prop) (b : Name → List Res → ℚ) (δ : ℚ) :
    Prop where
  wf : WellFounded Dep
  pos : 0 < δ
  reads : ∀ (q : Query) (w : ℕ) (S : Scope) (v : Expr) (o : Req → Res),
    winner (q.body p) q.P q.c = w → (q.body p)[w - 1]? = some (S, v) →
    Truthful p (q.frame w S) v o → ∀ rq ∈ reqsE o (q.frame w S) v,
      (rq.s ≠ q.s → Dep rq.s q.s) ∧ (rq.s = q.s → (q.frame w S).IsSame rq ∨ Shifted b δ q S rq)

/-- With finitely many streams, a relation with no cycle is well-founded. -/
theorem wf_of_acyclic {α : Type*} [Finite α] (R : α → α → Prop)
    (h : ∀ a, ¬ Relation.TransGen R a a) : WellFounded R := by
  haveI : IsTrans α (Relation.TransGen R) := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  haveI : Std.Irrefl (Relation.TransGen R) := ⟨h⟩
  exact Subrelation.wf (fun h => Relation.TransGen.single h)
    (Finite.wellFounded_of_trans_of_irrefl _)

/-! ## The measure -/

/-- `ρ = max(0, ⌊(c − b)/δ⌋ + 1)` for a finite `c`, and `0` otherwise. -/
noncomputable def rho (b : Name → List Res → ℚ) (δ : ℚ) (q : Query) : ℕ :=
  match q.c with
  | some (some x) => (⌊(x - b q.s q.args) / δ⌋ + 1).toNat
  | _ => 0

theorem rho_eq {b : Name → List Res → ℚ} {δ : ℚ} {q : Query} {x : ℚ} (h : q.c = QBar.ofRat x) :
    rho b δ q = (⌊(x - b q.s q.args) / δ⌋ + 1).toNat := by
  unfold rho
  rw [h]

/-- The key `(stream, ρ, visible entries)`, ordered lexicographically. -/
noncomputable def key (p : Prog) (b : Name → List Res → ℚ) (δ : ℚ) (q : Query) : Name × ℕ × ℕ :=
  (q.s, rho b δ q, (q.body p).length)

/-- The order on reads: down the streams, then down `ρ`, then down the visible entries. -/
def Below (p : Prog) (Dep : Name → Name → Prop) (b : Name → List Res → ℚ) (δ : ℚ)
    (q' q : Query) : Prop :=
  Prod.Lex Dep (Prod.Lex (· < ·) (· < ·)) (key p b δ q') (key p b δ q)

theorem below_wf {p : Prog} {Dep : Name → Name → Prop} {b : Name → List Res → ℚ} {δ : ℚ}
    (h : WellFounded Dep) : WellFounded (Below p Dep b δ) :=
  InvImage.wf _ (h.prod_lex (wellFounded_lt.prod_lex wellFounded_lt))

theorem body_length_le_take {p : Prog} {q : Query} :
    (q.body p).length ≤ (p q.s q.args).length := by
  unfold Query.body
  split
  · exact le_rfl
  · simp [List.length_take]

theorem query_s (fr : Frame) (rq : Req) : (fr.query rq).s = rq.s := rfl
theorem query_args (fr : Frame) (rq : Req) : (fr.query rq).args = rq.args := rfl
theorem query_c (fr : Frame) (rq : Req) : (fr.query rq).c = rq.c := rfl

/-- A same-coordinate read keeps `ρ` and sees fewer entries. -/
theorem same_step {p : Prog} {b : Name → List Res → ℚ} {δ : ℚ} {q : Query} {w : ℕ} {S : Scope}
    {rq : Req} (hw : winner (q.body p) q.P q.c = w) (hs : (q.frame w S).IsSame rq) :
    rho b δ ((q.frame w S).query rq) = rho b δ q ∧
      (((q.frame w S).query rq).body p).length < (q.body p).length := by
  obtain ⟨h1, h2, h3⟩ := hs
  obtain ⟨hw1, hwl, -⟩ := winner_entry (w := w) hw
  have hq : (q.frame w S).query rq =
      ⟨q.s, q.args, q.c, (if rq.inherit then S.inter q.P else Scope.line), some (w - 1)⟩ := by
    simp only [Query.frame] at h1 h2 h3
    simp [Frame.query, Query.frame, h1, h2, h3]
  refine ⟨by rw [hq]; rfl, ?_⟩
  rw [hq]
  exact (List.length_take_le (w - 1) (p q.s q.args)).trans_lt (by omega)

/-- A shifted read lowers `ρ`. -/
theorem shifted_step {p : Prog} {b : Name → List Res → ℚ} {δ : ℚ} (hδ : 0 < δ) {q : Query}
    {w : ℕ} {S : Scope} {v : Expr} {rq : Req} (hw : winner (q.body p) q.P q.c = w)
    (hv : (q.body p)[w - 1]? = some (S, v)) (hsh : Shifted b δ q S rq) :
    rho b δ ((q.frame w S).query rq) + 1 ≤ rho b δ q := by
  obtain ⟨x, y, hx, hy, hS, hd⟩ := hsh
  obtain ⟨-, -, e, he, hc, -⟩ := winner_entry (w := w) hw
  rw [hv, Option.some_inj] at he
  subst he
  have hb : b q.s q.args ≤ x := by
    have := (Scope.mem_def.1 hc).1
    rwa [hS, hx, QBar.ofRat_le_ofRat] at this
  rw [rho_eq (q := (q.frame w S).query rq) (x := y) hy, rho_eq hx, query_s, query_args]
  have h0 : 0 ≤ (x - b q.s q.args) / δ := div_nonneg (by linarith) hδ.le
  have h1 : (y - b rq.s rq.args) / δ ≤ (x - b q.s q.args) / δ - 1 := by
    rw [div_le_iff₀ hδ, sub_mul, div_mul_cancel₀ _ hδ.ne', one_mul]
    linarith
  have h2 : ⌊(y - b rq.s rq.args) / δ⌋ ≤ ⌊(x - b q.s q.args) / δ⌋ - 1 := by
    rw [← Int.floor_sub_one]
    exact Int.floor_mono h1
  have h3 : 0 ≤ ⌊(x - b q.s q.args) / δ⌋ := Int.floor_nonneg.2 h0
  omega

/-- Every read a value makes is below the read that makes it. -/
theorem below_of_req {p : Prog} {Dep : Name → Name → Prop} {b : Name → List Res → ℚ} {δ : ℚ}
    (h : Hyp p Dep b δ) {q : Query} {w : ℕ} {S : Scope} {v : Expr} {o : Req → Res}
    (hw : winner (q.body p) q.P q.c = w) (hv : (q.body p)[w - 1]? = some (S, v))
    (ho : Truthful p (q.frame w S) v o) {rq : Req} (hrq : rq ∈ reqsE o (q.frame w S) v) :
    Below p Dep b δ ((q.frame w S).query rq) q := by
  obtain ⟨hd, hself⟩ := h.reads q w S v o hw hv ho rq hrq
  unfold Below key
  simp only [Prod.lex_def, query_s]
  by_cases hs : rq.s = q.s
  · refine Or.inr ⟨hs, ?_⟩
    rcases hself hs with hsame | hsh
    · obtain ⟨h1, h2⟩ := same_step (b := b) (δ := δ) hw hsame
      exact Or.inr ⟨h1, h2⟩
    · exact Or.inl (by have := shifted_step h.pos hw hv hsh; omega)
  · exact Or.inl (hd hs)

/-! ## Every read finishes -/

/-- **VIII.G, termination.** Under the hypotheses, every read finishes. -/
theorem terminates {p : Prog} {Dep : Name → Name → Prop} {b : Name → List Res → ℚ} {δ : ℚ}
    (h : Hyp p Dep b δ) (q : Query) : ∃ r, Reads p q r := by
  refine (below_wf (p := p) (b := b) (δ := δ) h.wf).induction q
    (C := fun q => ∃ r, Reads p q r) fun q ih => ?_
  rcases winner_cases (q.body p) q.P q.c with hb | ⟨w, hw⟩
  · exact ⟨_, Read.gap hb⟩
  obtain ⟨-, -, ⟨S, v⟩, hv, -⟩ := winner_entry (w := w) hw
  let o : Req → Res := fun rq =>
    if hr : ∃ r, Reads p ((q.frame w S).query rq) r then hr.choose else .noval
  have ho : Truthful p (q.frame w S) v o := by
    intro rq _ r hr
    have hex : ∃ r, Reads p ((q.frame w S).query rq) r := ⟨r, hr⟩
    show (if hr : ∃ r, Reads p ((q.frame w S).query rq) r then hr.choose else .noval) = r
    rw [dif_pos hex]
    exact Read.det hex.choose_spec hr
  refine ⟨_, Reads.win o hw hv (fun rq hrq => ?_) rfl⟩
  have hex := ih _ (below_of_req h hw hv ho hrq)
  show Reads p _ (if hr : ∃ r, Reads p ((q.frame w S).query rq) r then hr.choose else .noval)
  rw [dif_pos hex]
  exact hex.choose_spec

/-! ## Chains of self-reads -/

/-- `q'` is a self-read made while reading `q`. -/
def SelfStep (p : Prog) (q q' : Query) : Prop :=
  ∃ (w : ℕ) (S : Scope) (v : Expr) (o : Req → Res), winner (q.body p) q.P q.c = w ∧
    (q.body p)[w - 1]? = some (S, v) ∧ Truthful p (q.frame w S) v o ∧
    ∃ rq ∈ reqsE o (q.frame w S) v, rq.s = q.s ∧ q' = (q.frame w S).query rq

/-- A chain of `k` nested self-reads below `q`: `k + 1` reads in all. -/
inductive SelfChain (p : Prog) : Query → ℕ → Prop
  | refl (q : Query) : SelfChain p q 0
  | step {q q' : Query} {k : ℕ} : SelfStep p q q' → SelfChain p q' k → SelfChain p q (k + 1)

/-- Each self-read lowers `ρ·(n + 1) + (visible entries)` by at least one. -/
theorem selfStep_potential {p : Prog} {Dep : Name → Name → Prop} {b : Name → List Res → ℚ}
    {δ : ℚ} (h : Hyp p Dep b δ) {n : ℕ} (hn : ∀ s args, (p s args).length ≤ n) {q q' : Query}
    (hs : SelfStep p q q') :
    rho b δ q' * (n + 1) + (q'.body p).length + 1 ≤ rho b δ q * (n + 1) + (q.body p).length := by
  obtain ⟨w, S, v, o, hw, hv, ho, rq, hrq, hss, rfl⟩ := hs
  rcases (h.reads q w S v o hw hv ho rq hrq).2 hss with hsame | hsh
  · obtain ⟨h1, h2⟩ := same_step (b := b) (δ := δ) hw hsame
    rw [h1]
    omega
  · have h1 := shifted_step h.pos hw hv hsh
    have h2 : (((q.frame w S).query rq).body p).length ≤ n :=
      body_length_le_take.trans (hn _ _)
    have h3 : (rho b δ ((q.frame w S).query rq) + 1) * (n + 1) ≤ rho b δ q * (n + 1) :=
      Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, one_mul] at h3
    omega

/-- **VIII.G, the chain bound.** Every chain of nested self-reads below `q` has at most
`(ρ(c) + 1)(n + 1)` reads, where every copy of every stream has at most `n` entries. -/
theorem chain_bound {p : Prog} {Dep : Name → Name → Prop} {b : Name → List Res → ℚ} {δ : ℚ}
    (h : Hyp p Dep b δ) {n : ℕ} (hn : ∀ s args, (p s args).length ≤ n) {q : Query} {k : ℕ}
    (hc : SelfChain p q k) : k + 1 ≤ (rho b δ q + 1) * (n + 1) := by
  have key : ∀ {q k}, SelfChain p q k → k ≤ rho b δ q * (n + 1) + (q.body p).length := by
    intro q k hc
    induction hc with
    | refl => exact Nat.zero_le _
    | step hs _ ih =>
      have := selfStep_potential h hn hs
      omega
  have h1 := key hc
  have h2 : (q.body p).length ≤ n := body_length_le_take.trans (hn _ _)
  rw [Nat.add_mul, one_mul]
  omega

/-! ## Infinite `b` or `c` -/

/-- A binary operation on readings, as an `op`. -/
def bin (g : Res → Res → Res) : List Res → Res
  | [a, b] => g a b
  | _ => .err

/-- `m() { [⇒] : m(t - 1ₜ) + 1 }`: its only scope starts at `b = −∞`, and its self-read is
at `c − 1`. -/
def mVal : Expr :=
  .op (bin Res.add) [.read "m" (.op (bin Res.sub) [.coord, .lit (.q 1)]), .lit (.q 1)]

def mProg : Prog := fun s _ => if s = "m" then [(Scope.line, mVal)] else []

theorem m_never_aux {q : Query} {r : Res} (h : Reads mProg q r) :
    q.s = "m" → q.upto = none → q.P = Scope.line → ∀ x : ℚ, q.c = QBar.ofRat x → False := by
  induction h with
  | @gap q hb =>
    intro hs hu hP x _
    have hbody : q.body mProg = [(Scope.line, mVal)] := by
      simp [Query.body, hu, mProg, hs]
    rw [hbody, hP] at hb
    exact winner_eq_bot.1 hb 1 ⟨le_rfl, _, rfl, Scope.mem_line _, Scope.mem_line _⟩
  | @win q w S v o hw hv _ _ ih =>
    intro hs hu hP x hx
    have hbody : q.body mProg = [(Scope.line, mVal)] := by
      simp [Query.body, hu, mProg, hs]
    rw [hbody] at hw hv
    have hw1 : w = 1 := by
      obtain ⟨h1, h2, -⟩ := winner_entry hw
      simp only [List.length_cons, List.length_nil] at h2
      omega
    subst hw1
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some_inj, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    have hreq : (⟨"m", [], QBar.ofRat (x - 1), false⟩ : Req) ∈ reqsE o (q.frame 1 Scope.line) mVal := by
      simp [mVal, reqsE, reqsL, evalE, evalL, bin, Query.frame, hx]
    refine ih _ hreq rfl ?_ rfl (x - 1) rfl
    simp only [Frame.query, Query.frame, hx, hs, QBar.ofRat_inj]
    rw [ite_eq_right]
    rintro ⟨-, -, h⟩
    linarith

/-- **Infinite `b`.** `m` reads itself at `c − 1`, from an entry whose scope starts at `−∞`, and
no read of `m` at a finite coordinate finishes. -/
theorem m_never (x : ℚ) (r : Res) : ¬ Reads mProg (Query.top "m" [] (QBar.ofRat x)) r :=
  fun h => m_never_aux h rfl rfl rfl x rfl

/-- `x(a) { [⇒] : 0, [aₜ ⇒] : x((a + 1)ₜ) }`, as in III.B: each call is a copy whose recursive
scope starts at `a + 1`. -/
def xBody (a : ℚ) : Body Expr :=
  [(Scope.line, .lit (.q 0)), (⟨QBar.ofRat a, ⊤⟩, .call "x" [.lit (.q (a + 1))])]

def xProg : Prog := fun s args =>
  if s = "x" then
    match args with
    | [.num (some (some a))] => xBody a
    | _ => []
  else []

theorem x_never_aux {q : Query} {r : Res} (h : Reads xProg q r) :
    q.s = "x" → q.upto = none → q.c = ⊤ → ⊤ ∈ q.P → ∀ a : ℚ, q.args = [.q a] → False := by
  induction h with
  | @gap q hb =>
    intro hs hu hc hP a ha
    have hbody : q.body xProg = xBody a := by
      simp [Query.body, hu, xProg, hs, ha]
    rw [hbody, hc] at hb
    exact winner_eq_bot.1 hb 2 ⟨by omega, _, rfl, Scope.mem_def.2 ⟨le_top, le_rfl⟩, hP⟩
  | @win q w S v o hw hv _ _ ih =>
    intro hs hu hc hP a ha
    have hbody : q.body xProg = xBody a := by
      simp [Query.body, hu, xProg, hs, ha]
    rw [hbody] at hw hv
    have hw2 : w = 2 := by
      obtain ⟨hcov, hmax⟩ := winner_eq_coe.1 hw
      have h2 := hmax 2 ⟨by omega, _, rfl, by rw [hc]; exact Scope.mem_def.2 ⟨le_top, le_rfl⟩,
        by rw [hc]; exact hP⟩
      have h3 := hcov.le_length
      simp only [xBody, List.length_cons, List.length_nil] at h3
      omega
    subst hw2
    simp only [xBody, Nat.add_one_sub_one, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some_inj, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    have hreq : (⟨"x", [.q (a + 1)], ⊤, true⟩ : Req) ∈
        reqsE o (q.frame 2 ⟨QBar.ofRat a, ⊤⟩) (.call "x" [.lit (.q (a + 1))]) := by
      simp [reqsE, reqsL, evalL, evalE, Query.frame, hc]
    refine ih _ hreq rfl ?_ rfl ?_ (a + 1) rfl
    · simp only [Frame.query, Query.frame, hs, ha, hc]
      rw [ite_eq_right]
      rintro ⟨-, h, -⟩
      simp only [List.cons.injEq, Res.num.injEq, QBar.ofRat_inj, and_true] at h
      linarith
    · simp only [Frame.query, Query.frame, ite_true, Scope.mem_inter]
      rw [← hc]
      exact ⟨Scope.mem_def.2 ⟨by rw [hc]; exact le_top, by rw [hc]⟩, hc ▸ hP⟩

/-- **Infinite `c`.** At `c = +∞` every copy's recursive entry wins, the distance `c − b` never
shrinks, and the read of `x(0)` never finishes. -/
theorem x_never (r : Res) : ¬ Reads xProg (Query.top "x" [.q 0] ⊤) r :=
  fun h => x_never_aux h rfl rfl rfl (Scope.mem_line _) 0 rfl

end Isn
