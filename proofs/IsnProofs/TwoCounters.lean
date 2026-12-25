import IsnProofs.Termination

/-!
# VIII.I. Two counters

**Claim.** Without a step budget, ISN can simulate any two-counter machine. So no algorithm
decides, for every stream, whether it ever reads *no value*.

This file builds the program of VIII.I (`q`, `a`, `b`, `zero`, `gap_at_h` and `probe`, with
`zero` from V.B) for any two-counter machine, and proves the simulation. At every finite
coordinate `t`:

* `q`, `a` and `b` read the machine's instruction and counters after `⌊t⌋` steps, or after
  none when `t < 0` (`simulation`);
* `probe` reads no value exactly when the machine has halted within those steps
  (`probe_noval_iff`), so `probe` ever reads no value exactly when the machine halts
  (`probe_ever_noval_iff`).

The undecidability of halting for two-counter machines (Minsky, 1967) is not in Mathlib, so the
last step of the claim is not mechanised here.

At `t = +∞`, `t - 1ₜ = +∞`. `q(+∞)` and `a(+∞)` can then read each other at the same coordinate,
a cycle through two streams that VIII.G does not cover. So "every read finishes, by VIII.G" holds
only at finite `t`, which is all the claim needs.
-/

namespace Isn

namespace TwoCounters

/-! ## Machines -/

/-- An instruction other than HALT. Counter `false` is `A`, counter `true` is `B`. -/
inductive Instr where
  | inc (r : Bool) (j : ℕ)
  | jzdec (r : Bool) (j k : ℕ)

/-- A machine with instructions `1, …, h`. Instruction `h` is HALT; `ins i` is instruction `i`
for `1 ≤ i < h`. -/
structure Machine where
  h : ℕ
  ins : ℕ → Instr

/-- A configuration: the current instruction and the two counters. -/
structure Cfg where
  i : ℕ
  A : ℕ
  B : ℕ

def Cfg.cnt (c : Cfg) : Bool → ℕ
  | false => c.A
  | true => c.B

namespace Machine

variable (M : Machine)

/-- Every target is an instruction, and there is at least one instruction. -/
def WF : Prop :=
  1 ≤ M.h ∧ ∀ i, 1 ≤ i → i < M.h →
    match M.ins i with
    | .inc _ j => 1 ≤ j ∧ j ≤ M.h
    | .jzdec _ j k => 1 ≤ j ∧ j ≤ M.h ∧ 1 ≤ k ∧ k ≤ M.h

/-- One step. HALT stays where it is. -/
def step (c : Cfg) : Cfg :=
  if c.i = M.h then c
  else
    match M.ins c.i with
    | .inc false j => ⟨j, c.A + 1, c.B⟩
    | .inc true j => ⟨j, c.A, c.B + 1⟩
    | .jzdec r j k =>
      if c.cnt r = 0 then ⟨j, c.A, c.B⟩
      else
        match r with
        | false => ⟨k, c.A - 1, c.B⟩
        | true => ⟨k, c.A, c.B - 1⟩

/-- The configuration after `m` steps, from instruction 1 with both counters at 0. -/
def run : ℕ → Cfg
  | 0 => ⟨1, 0, 0⟩
  | m + 1 => M.step (run m)

theorem run_range (hM : M.WF) (m : ℕ) : 1 ≤ (M.run m).i ∧ (M.run m).i ≤ M.h := by
  induction m with
  | zero => exact ⟨le_rfl, hM.1⟩
  | succ m ih =>
    simp only [run, step]
    split_ifs with hh
    · exact ih
    · have hw := hM.2 _ ih.1 (lt_of_le_of_ne ih.2 hh)
      split <;> rename_i heq <;> rw [heq] at hw
      · exact hw
      · exact hw
      · split_ifs
        · exact ⟨hw.1, hw.2.1⟩
        · split <;> exact ⟨hw.2.2.1, hw.2.2.2⟩

/-- HALT is absorbing, so "halted within `m` steps" is "at HALT after `m` steps". -/
theorem halted_within (m : ℕ) : (M.run m).i = M.h ↔ ∃ m' ≤ m, (M.run m').i = M.h := by
  refine ⟨fun h => ⟨m, le_rfl, h⟩, ?_⟩
  induction m with
  | zero =>
    rintro ⟨m', hm', h⟩
    rwa [Nat.le_zero.1 hm'] at h
  | succ m ih =>
    rintro ⟨m', hm', h⟩
    rcases Nat.lt_or_eq_of_le hm' with hlt | rfl
    · have hm := ih ⟨m', by omega, h⟩
      rw [run, step, ite_eq_left hm]
      exact hm
    · exact h

end Machine

/-! ## The program -/

/-- `t - 1ₜ`. -/
def sub1 : Expr := .op (bin Res.sub) [.coord, .lit (.q 1)]
/-- `s(t - 1ₜ)`. -/
def prev (s : Name) : Expr := .read s sub1
def litN (x : ℚ) : Expr := .lit (.q x)
def addE (e f : Expr) : Expr := .op (bin Res.add) [e, f]
def subE (e f : Expr) : Expr := .op (bin Res.sub) [e, f]
def mulE (e f : Expr) : Expr := .op (bin Res.mul) [e, f]

/-- The stream of counter `r`. -/
def cname : Bool → Name
  | false => "a"
  | true => "b"

/-- `is_i = zero((q(t - 1ₜ) - i)ₜ)`. -/
def isE (i : ℕ) : Expr := .read "zero" (subE (prev "q") (litN i))
/-- `z_r = zero(r(t - 1ₜ)ₜ)`. -/
def zE (r : Bool) : Expr := .read "zero" (prev (cname r))

/-- A sum, `e₁ + (e₂ + (⋯ + 0))`. -/
def sumE : List Expr → Expr
  | [] => litN 0
  | e :: es => addE e (sumE es)

variable (M : Machine)

/-- The term of `Q` for instruction `i`. -/
def term (i : ℕ) : Expr :=
  if i = M.h then mulE (isE i) (litN M.h)
  else
    match M.ins i with
    | .inc _ j => mulE (isE i) (litN j)
    | .jzdec r j k =>
      mulE (isE i) (addE (mulE (zE r) (litN j)) (mulE (subE (litN 1) (zE r)) (litN k)))

/-- `Q`, one term per instruction `1, …, h`. -/
def QE : Expr := sumE ((List.range' 1 M.h).map (term M))

/-- `ΔA` (`r = false`) or `ΔB` (`r = true`) over the instructions `is`: add `is_i` for each
INC(`r`, ·), subtract `is_i · (1 - z_r)` for each JZDEC(`r`, ·, ·). -/
def dE (r : Bool) : List ℕ → Expr
  | [] => litN 0
  | i :: is =>
    match M.ins i with
    | .inc r' _ => if r' = r then addE (isE i) (dE r is) else dE r is
    | .jzdec r' _ _ =>
      if r' = r then subE (dE r is) (mulE (isE i) (subE (litN 1) (zE r))) else dE r is

/-- The instructions other than HALT. -/
def nonHalt : List ℕ := List.range' 1 (M.h - 1)

/-- The program of VIII.I. -/
def prog : Prog := fun s _ =>
  if s = "q" then [(Scope.line, litN 1), (⟨QBar.ofRat 1, ⊤⟩, QE M)]
  else if s = "a" then
    [(Scope.line, litN 0), (⟨QBar.ofRat 1, ⊤⟩, addE (prev "a") (dE M false (nonHalt M)))]
  else if s = "b" then
    [(Scope.line, litN 0), (⟨QBar.ofRat 1, ⊤⟩, addE (prev "b") (dE M true (nonHalt M)))]
  else if s = "zero" then [(Scope.line, litN 0), (⟨QBar.ofRat 0, QBar.ofRat 0⟩, litN 1)]
  else if s = "gap_at_h" then [(⟨⊥, QBar.ofRat (M.h - 1)⟩, litN 0)]
  else if s = "probe" then [(Scope.line, .read "gap_at_h" (.read "q" .coord))]
  else []

/-! ## Intended readings -/

/-- The configuration that `q`, `a` and `b` stand for at `x`. -/
def cfgAt (x : ℚ) : Cfg := M.run ⌊x⌋.toNat

/-- `zero` at `c`. -/
noncomputable def zv (c : QBar) : Res := if c = QBar.ofRat 0 then .q 1 else .q 0

/-- `gap_at_h` at `c`. -/
noncomputable def gv (c : QBar) : Res := if c ≤ QBar.ofRat (M.h - 1) then .q 0 else .noval

/-- The readings of every request the program makes. -/
noncomputable def orc (rq : Req) : Res :=
  if rq.s = "zero" then zv rq.c
  else if rq.s = "gap_at_h" then gv M rq.c
  else
    match rq.c with
    | some (some x) =>
      if rq.s = "q" then .q (cfgAt M x).i
      else if rq.s = "a" then .q (cfgAt M x).A
      else .q (cfgAt M x).B
    | _ => .noval

theorem orc_q (x : ℚ) : orc M ⟨"q", [], QBar.ofRat x, false⟩ = .q (cfgAt M x).i := by
  simp [orc]

theorem orc_cnt (r : Bool) (x : ℚ) :
    orc M ⟨cname r, [], QBar.ofRat x, false⟩ = .q ((cfgAt M x).cnt r) := by
  cases r <;> simp [orc, cname, Cfg.cnt]

theorem orc_zero (c : QBar) : orc M ⟨"zero", [], c, false⟩ = zv c := by
  simp [orc]

theorem orc_gap (c : QBar) : orc M ⟨"gap_at_h", [], c, false⟩ = gv M c := by
  simp [orc]

/-! ## Evaluation -/

section Eval

variable {M} {fr : Frame} {t : ℚ}

theorem ev_lit (o : Req → Res) (x : ℚ) : evalE o fr (litN x) = .q x := rfl

theorem ev_bin (o : Req → Res) (g : Res → Res → Res) (e f : Expr) :
    evalE o fr (.op (bin g) [e, f]) = g (evalE o fr e) (evalE o fr f) := by
  simp [evalE, evalL, bin]

theorem reqs_bin (o : Req → Res) (g : Res → Res → Res) (e f : Expr) :
    reqsE o fr (.op (bin g) [e, f]) = reqsE o fr e ++ reqsE o fr f := by
  simp [reqsE, reqsL]

theorem ev_sub1 (o : Req → Res) (hc : fr.c = QBar.ofRat t) : evalE o fr sub1 = .q (t - 1) := by
  rw [sub1, ev_bin]
  change Res.sub (.num fr.c) (.q 1) = _
  rw [hc]
  exact Res.sub_q t 1

theorem ev_prev (o : Req → Res) (hc : fr.c = QBar.ofRat t) (s : Name) :
    evalE o fr (prev s) = o ⟨s, [], QBar.ofRat (t - 1), false⟩ := by
  simp only [prev, evalE]
  rw [ev_sub1 o hc]

theorem reqs_prev (o : Req → Res) (hc : fr.c = QBar.ofRat t) (s : Name) :
    reqsE o fr (prev s) = [⟨s, [], QBar.ofRat (t - 1), false⟩] := by
  simp only [prev, reqsE]
  rw [ev_sub1 o hc]
  simp [sub1, reqsE, reqsL]

/-- `[cfg.i = i]`. -/
def isV (c : Cfg) (i : ℕ) : ℚ := if c.i = i then 1 else 0
/-- `[cfg.cnt r = 0]`. -/
def zV (c : Cfg) (r : Bool) : ℚ := if c.cnt r = 0 then 1 else 0

theorem zv_ofRat (x : ℚ) : zv (QBar.ofRat x) = .q (if x = 0 then 1 else 0) := by
  by_cases h : x = 0 <;> simp [zv, QBar.ofRat_inj, h]

theorem ev_isE (hc : fr.c = QBar.ofRat t) (i : ℕ) :
    evalE (orc M) fr (isE i) = .q (isV (cfgAt M (t - 1)) i) := by
  simp only [isE, evalE]
  rw [subE, ev_bin, ev_prev _ hc, orc_q, ev_lit, Res.sub_q]
  show orc M ⟨"zero", [], _, false⟩ = _
  rw [orc_zero, zv_ofRat]
  simp [isV, sub_eq_zero]

theorem ev_zE (hc : fr.c = QBar.ofRat t) (r : Bool) :
    evalE (orc M) fr (zE r) = .q (zV (cfgAt M (t - 1)) r) := by
  simp only [zE, evalE]
  rw [ev_prev _ hc, orc_cnt]
  show orc M ⟨"zero", [], _, false⟩ = _
  rw [orc_zero, zv_ofRat]
  simp [zV]

/-- The value of the term of instruction `i`. -/
def termV (M : Machine) (c : Cfg) (i : ℕ) : ℚ :=
  if i = M.h then isV c i * M.h
  else
    match M.ins i with
    | .inc _ j => isV c i * j
    | .jzdec r j k => isV c i * (zV c r * j + (1 - zV c r) * k)

theorem ev_term (hc : fr.c = QBar.ofRat t) (i : ℕ) :
    evalE (orc M) fr (term M i) = .q (termV M (cfgAt M (t - 1)) i) := by
  unfold term termV
  split_ifs
  · rw [mulE, ev_bin, ev_isE hc, ev_lit, Res.mul_q]
  · split
    · rw [mulE, ev_bin, ev_isE hc, ev_lit, Res.mul_q]
    · simp only [mulE, addE, subE, ev_bin, ev_isE hc, ev_zE hc, ev_lit, Res.mul_q, Res.add_q,
        Res.sub_q]

theorem ev_sum (o : Req → Res) (es : List Expr) (vs : List ℚ)
    (h : List.Forall₂ (fun e v => evalE o fr e = .q v) es vs) :
    evalE o fr (sumE es) = .q vs.sum := by
  induction h with
  | nil => rfl
  | cons he _ ih => rw [sumE, addE, ev_bin, he, ih, Res.add_q, List.sum_cons]

theorem ev_QE (hc : fr.c = QBar.ofRat t) :
    evalE (orc M) fr (QE M) =
      .q ((List.range' 1 M.h).map (termV M (cfgAt M (t - 1)))).sum := by
  apply ev_sum
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.2 fun i _ => ev_term hc i

/-- The contribution of instruction `i` to `Δr`. -/
def dV (M : Machine) (c : Cfg) (r : Bool) (i : ℕ) : ℚ :=
  match M.ins i with
  | .inc r' _ => if r' = r then isV c i else 0
  | .jzdec r' _ _ => if r' = r then -(isV c i * (1 - zV c r)) else 0

theorem ev_dE (hc : fr.c = QBar.ofRat t) (r : Bool) (is : List ℕ) :
    evalE (orc M) fr (dE M r is) = .q (is.map (dV M (cfgAt M (t - 1)) r)).sum := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [dE, dV, List.map_cons, List.sum_cons]
    split
    · split_ifs
      · rw [addE, ev_bin, ev_isE hc, ih, Res.add_q]
      · rw [ih, zero_add]
    · split_ifs
      · simp only [subE, mulE, ev_bin, ih, ev_isE hc, ev_zE hc, ev_lit, Res.sub_q, Res.mul_q]
        congr 2
        ring
      · rw [ih, zero_add]

end Eval

/-! ## Arithmetic of the terms -/

theorem sum_ite {L : List ℕ} (hL : L.Nodup) (c : ℕ) (g : ℕ → ℚ) :
    (L.map fun i => if c = i then g i else 0).sum = if c ∈ L then g c else 0 := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.nodup_cons] at hL
    rw [List.map_cons, List.sum_cons, ih hL.2]
    by_cases hci : c = i
    · subst hci
      simp [hL.1]
    · simp [hci]

/-- The next instruction, as `Q` computes it. -/
def nextV (c : Cfg) (i : ℕ) : ℚ :=
  if i = M.h then M.h
  else
    match M.ins i with
    | .inc _ j => j
    | .jzdec r j k => if c.cnt r = 0 then j else k

theorem termV_eq (c : Cfg) (i : ℕ) : termV M c i = if c.i = i then nextV M c i else 0 := by
  unfold termV nextV isV zV
  by_cases hci : c.i = i
  · simp only [hci, ite_true, one_mul]
    split_ifs
    · rfl
    · split
      · rfl
      · split_ifs <;> ring
  · simp only [hci, ite_false, zero_mul]
    split_ifs
    · rfl
    · split <;> rfl

theorem sum_termV (hM : M.WF) (c : Cfg) (hc : 1 ≤ c.i ∧ c.i ≤ M.h) :
    ((List.range' 1 M.h).map (termV M c)).sum = (M.step c).i := by
  rw [show termV M c = fun i => if c.i = i then nextV M c i else 0 from funext (termV_eq M c),
    sum_ite List.nodup_range' c.i (nextV M c), ite_eq_left (List.mem_range'_1.2 (by omega))]
  unfold nextV Machine.step
  split_ifs with hh
  · rw [hh]
  · cases hi : M.ins c.i with
    | inc r j => cases r <;> rfl
    | jzdec r j k =>
      by_cases h : c.cnt r = 0
      · simp [h]
      · cases r <;> simp [h]

/-- The change of counter `r` at instruction `i`. -/
def dcur (c : Cfg) (r : Bool) (i : ℕ) : ℚ :=
  match M.ins i with
  | .inc r' _ => if r' = r then 1 else 0
  | .jzdec r' _ _ => if r' = r then (if c.cnt r = 0 then 0 else -1) else 0

theorem dV_eq (c : Cfg) (r : Bool) (i : ℕ) : dV M c r i = if c.i = i then dcur M c r i else 0 := by
  unfold dV dcur isV zV
  by_cases hci : c.i = i
  · simp only [hci, ite_true]
    split
    · rfl
    · split_ifs <;> ring
  · simp only [hci, ite_false, zero_mul, one_mul]
    split
    · split_ifs <;> rfl
    · split_ifs <;> simp

theorem cnt_step (hM : M.WF) (c : Cfg) (hc : 1 ≤ c.i ∧ c.i ≤ M.h) (r : Bool) :
    (c.cnt r : ℚ) + ((nonHalt M).map (dV M c r)).sum = ((M.step c).cnt r : ℚ) := by
  unfold nonHalt
  rw [show dV M c r = fun i => if c.i = i then dcur M c r i else 0 from funext (dV_eq M c r),
    sum_ite List.nodup_range' c.i (dcur M c r)]
  by_cases hh : c.i = M.h
  · rw [ite_eq_right (by rw [List.mem_range'_1]; omega)]
    simp [Machine.step, hh]
  · rw [ite_eq_left (by rw [List.mem_range'_1]; omega)]
    have sub_one (n : ℕ) (hn : n ≠ 0) : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hn), Nat.cast_one]
    cases hi : M.ins c.i with
    | inc r' j =>
      cases r' <;> cases r <;> simp [Machine.step, dcur, hh, hi, Cfg.cnt]
    | jzdec r' j k =>
      by_cases h0 : c.cnt r' = 0
      · cases r' <;> cases r <;> simp_all [Machine.step, dcur, Cfg.cnt]
      · cases r' <;> cases r <;> simp_all [Machine.step, dcur, Cfg.cnt, sub_one, sub_eq_add_neg]

/-! ## Reads -/

section Reads

variable {M}

theorem winner_two {V : Type*} {S₁ S₂ : Scope} {v₁ v₂ : V} {P : Scope} {c : QBar}
    (h₁ : c ∈ S₁) (hP : c ∈ P) :
    winner [(S₁, v₁), (S₂, v₂)] P c = if c ∈ S₂ then ((2 : ℕ) : WithBot ℕ) else ((1 : ℕ) : WithBot ℕ) := by
  split_ifs with h₂
  · exact winner_eq_coe.2 ⟨⟨by omega, _, rfl, h₂, hP⟩, fun j hj => hj.le_length⟩
  · refine winner_eq_coe.2 ⟨⟨le_rfl, _, rfl, h₁, hP⟩, fun j hj => ?_⟩
    have := hj.le_length
    obtain ⟨hj1, e, he, hc, -⟩ := hj
    simp only [List.length_cons, List.length_nil] at this
    by_contra hne
    have hj2 : j = 2 := by omega
    subst hj2
    simp only [Nat.add_one_sub_one, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some_inj] at he
    subst he
    exact h₂ hc

theorem body_top (s : Name) (c : QBar) : (Query.top s [] c).body (prog M) = prog M s [] := rfl

/-- `zero` reads 1 at 0 and 0 everywhere else. -/
theorem zero_reads (c : QBar) : Reads (prog M) (Query.top "zero" [] c) (zv c) := by
  have hb : (Query.top "zero" [] c).body (prog M) =
      [(Scope.line, litN 0), (⟨QBar.ofRat 0, QBar.ofRat 0⟩, litN 1)] := by
    rw [body_top]; simp [prog]
  have hw := winner_two (v₁ := litN 0) (v₂ := litN 1) (S₂ := ⟨QBar.ofRat 0, QBar.ofRat 0⟩)
    (Scope.mem_line c) (Scope.mem_line c)
  rw [← hb] at hw
  have hz : c ∈ (⟨QBar.ofRat 0, QBar.ofRat 0⟩ : Scope) ↔ c = QBar.ofRat 0 := by
    rw [Scope.mem_def]
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
  unfold zv
  split_ifs at hw with h
  · rw [ite_eq_left (hz.1 h)]
    exact Reads.win (o := fun _ => .noval) hw (by rw [hb]; rfl) (by simp [litN, reqsE]) rfl
  · rw [ite_eq_right (fun h' => h (hz.2 h'))]
    exact Reads.win (o := fun _ => .noval) hw (by rw [hb]; rfl) (by simp [litN, reqsE]) rfl

/-- `gap_at_h` has a value only at coordinates up to `h - 1`. -/
theorem gap_reads (c : QBar) : Reads (prog M) (Query.top "gap_at_h" [] c) (gv M c) := by
  have hb : (Query.top "gap_at_h" [] c).body (prog M) = [(⟨⊥, QBar.ofRat (M.h - 1)⟩, litN 0)] := by
    rw [body_top]; simp [prog]
  have hw : winner ((Query.top "gap_at_h" [] c).body (prog M)) Scope.line c =
      if c ∈ (⟨⊥, QBar.ofRat (M.h - 1)⟩ : Scope) ∧ c ∈ Scope.line then ((1 : ℕ) : WithBot ℕ)
      else ⊥ := by
    rw [hb, winner_singleton] <;> rfl
  have hm : c ∈ (⟨⊥, QBar.ofRat (M.h - 1)⟩ : Scope) ∧ c ∈ Scope.line ↔
      c ≤ QBar.ofRat (M.h - 1) := by
    rw [Scope.mem_def]
    exact ⟨fun h => h.1.2, fun h => ⟨⟨bot_le, h⟩, Scope.mem_line c⟩⟩
  unfold gv
  split_ifs at hw with h
  · rw [ite_eq_left (hm.1 h)]
    exact Reads.win (o := fun _ => .noval) hw (by rw [hb]; rfl) (by simp [litN, reqsE]) rfl
  · rw [ite_eq_right (fun h' => h (hm.2 h'))]
    exact Read.gap hw

/-- A request the value of `q`, `a` or `b` makes at `t`: a read of `zero`, or a read of `q`,
`a` or `b` at `t - 1`. -/
def OK (t : ℚ) (rq : Req) : Prop :=
  rq.args = [] ∧ rq.inherit = false ∧
    (rq.s = "zero" ∨ (rq.c = QBar.ofRat (t - 1) ∧ (rq.s = "q" ∨ rq.s = "a" ∨ rq.s = "b")))

section OKs

variable {fr : Frame} {t : ℚ} {o : Req → Res}

theorem ok_lit (x : ℚ) : ∀ rq ∈ reqsE o fr (litN x), OK t rq := by
  simp [litN, reqsE]

theorem ok_bin {g : Res → Res → Res} {e f : Expr} (he : ∀ rq ∈ reqsE o fr e, OK t rq)
    (hf : ∀ rq ∈ reqsE o fr f, OK t rq) : ∀ rq ∈ reqsE o fr (.op (bin g) [e, f]), OK t rq := by
  intro rq hrq
  rw [reqs_bin, List.mem_append] at hrq
  exact hrq.elim (he rq) (hf rq)

theorem ok_prev (hc : fr.c = QBar.ofRat t) {s : Name} (hs : s = "q" ∨ s = "a" ∨ s = "b") :
    ∀ rq ∈ reqsE o fr (prev s), OK t rq := by
  rw [reqs_prev o hc]
  intro rq hrq
  rw [List.mem_singleton] at hrq
  subst hrq
  exact ⟨rfl, rfl, Or.inr ⟨rfl, hs⟩⟩

theorem ok_zero {e : Expr} (he : ∀ rq ∈ reqsE o fr e, OK t rq) :
    ∀ rq ∈ reqsE o fr (.read "zero" e), OK t rq := by
  intro rq hrq
  simp only [reqsE, List.mem_append] at hrq
  rcases hrq with hrq | hrq
  · exact he rq hrq
  · split at hrq
    · rw [List.mem_singleton] at hrq
      subst hrq
      exact ⟨rfl, rfl, Or.inl rfl⟩
    · simp at hrq

theorem ok_isE (hc : fr.c = QBar.ofRat t) (i : ℕ) : ∀ rq ∈ reqsE o fr (isE i), OK t rq :=
  ok_zero (ok_bin (ok_prev hc (Or.inl rfl)) (ok_lit _))

theorem ok_zE (hc : fr.c = QBar.ofRat t) (r : Bool) : ∀ rq ∈ reqsE o fr (zE r), OK t rq :=
  ok_zero (ok_prev hc (by cases r <;> simp [cname]))

theorem ok_term (hc : fr.c = QBar.ofRat t) (i : ℕ) : ∀ rq ∈ reqsE o fr (term M i), OK t rq := by
  unfold term
  split_ifs
  · exact ok_bin (ok_isE hc i) (ok_lit _)
  · split
    · exact ok_bin (ok_isE hc i) (ok_lit _)
    · exact ok_bin (ok_isE hc i) (ok_bin (ok_bin (ok_zE hc _) (ok_lit _))
        (ok_bin (ok_bin (ok_lit _) (ok_zE hc _)) (ok_lit _)))

theorem ok_sum {es : List Expr} (h : ∀ e ∈ es, ∀ rq ∈ reqsE o fr e, OK t rq) :
    ∀ rq ∈ reqsE o fr (sumE es), OK t rq := by
  induction es with
  | nil => exact ok_lit _
  | cons e es ih =>
    exact ok_bin (h e List.mem_cons_self) (ih fun e' he' => h e' (List.mem_cons_of_mem _ he'))

theorem ok_QE (hc : fr.c = QBar.ofRat t) : ∀ rq ∈ reqsE o fr (QE M), OK t rq :=
  ok_sum fun e he => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
    exact ok_term hc i

theorem ok_dE (hc : fr.c = QBar.ofRat t) (r : Bool) (is : List ℕ) :
    ∀ rq ∈ reqsE o fr (dE M r is), OK t rq := by
  induction is with
  | nil => exact ok_lit _
  | cons i is ih =>
    unfold dE
    split
    · split_ifs
      · exact ok_bin (ok_isE hc i) ih
      · exact ih
    · split_ifs
      · exact ok_bin ih (ok_bin (ok_isE hc i) (ok_bin (ok_lit _) (ok_zE hc r)))
      · exact ih

end OKs

/-- The intended readings of `q`, `a` and `b` at `x`. -/
def Correct (M : Machine) (x : ℚ) : Prop :=
  Reads (prog M) (Query.top "q" [] (QBar.ofRat x)) (.q (cfgAt M x).i) ∧
    Reads (prog M) (Query.top "a" [] (QBar.ofRat x)) (.q (cfgAt M x).A) ∧
    Reads (prog M) (Query.top "b" [] (QBar.ofRat x)) (.q (cfgAt M x).B)

/-- From `t ≥ 1`, every request is answered correctly when `q`, `a` and `b` are correct at
`t - 1`. -/
theorem reqs_read {s : Name} (hs : s = "q" ∨ s = "a" ∨ s = "b") {t : ℚ} (ih : Correct M (t - 1))
    {S : Scope} {rq : Req} (hok : OK t rq) :
    Reads (prog M) (((Query.top s [] (QBar.ofRat t)).frame 2 S).query rq) (orc M rq) := by
  obtain ⟨ha, hi, hk⟩ := hok
  obtain ⟨rs, rargs, rc, rinh⟩ := rq
  simp only at ha hi hk
  subst ha hi
  have hne : ¬ (rs = s ∧ True ∧ rc = QBar.ofRat t) := by
    rintro ⟨rfl, -, rfl⟩
    rcases hk with h | ⟨h, -⟩
    · rcases hs with rfl | rfl | rfl <;> exact absurd h (by decide)
    · rw [QBar.ofRat_inj] at h
      linarith
  have hq : ((Query.top s [] (QBar.ofRat t)).frame 2 S).query ⟨rs, [], rc, false⟩ =
      Query.top rs [] rc := by
    simp only [Frame.query, Query.frame, Query.top, Bool.false_eq_true, ↓reduceIte,
      ite_eq_right hne]
  rw [hq]
  rcases hk with rfl | ⟨rfl, hs'⟩
  · rw [orc_zero]
    exact zero_reads rc
  · rcases hs' with rfl | rfl | rfl
    · rw [orc_q]; exact ih.1
    · rw [show "a" = cname false from rfl, orc_cnt]; exact ih.2.1
    · rw [show "b" = cname true from rfl, orc_cnt]; exact ih.2.2

/-- A stream with base `lit` and a recursive entry `[1ₜ ⇒] : V` reads at `t ≥ 1` the value of
`V`, when every request of `V` is `OK` and the readings at `t - 1` are correct. -/
theorem step_read {s : Name} (hs : s = "q" ∨ s = "a" ∨ s = "b") {base : ℚ} {V : Expr}
    (hb : prog M s [] = [(Scope.line, litN base), (⟨QBar.ofRat 1, ⊤⟩, V)]) {t : ℚ} (ht : 1 ≤ t)
    (ih : Correct M (t - 1))
    (hok : ∀ rq ∈ reqsE (orc M) ((Query.top s [] (QBar.ofRat t)).frame 2 ⟨QBar.ofRat 1, ⊤⟩) V,
      OK t rq) :
    Reads (prog M) (Query.top s [] (QBar.ofRat t))
      (evalE (orc M) ((Query.top s [] (QBar.ofRat t)).frame 2 ⟨QBar.ofRat 1, ⊤⟩) V) := by
  have hw : winner ((Query.top s [] (QBar.ofRat t)).body (prog M)) Scope.line (QBar.ofRat t) = (2 : ℕ) := by
    rw [body_top, hb, winner_two (Scope.mem_line _) (Scope.mem_line _),
      ite_eq_left (Scope.mem_def.2 ⟨QBar.ofRat_le_ofRat.2 ht, le_top⟩)]
  refine Reads.win (orc M) hw (by rw [body_top, hb]; rfl) (fun rq hrq => ?_) rfl
  exact reqs_read hs ih (hok rq hrq)

/-- Below 1 only the base covers. -/
theorem base_read {s : Name} {base : ℚ} {V : Expr}
    (hb : prog M s [] = [(Scope.line, litN base), (⟨QBar.ofRat 1, ⊤⟩, V)]) {t : ℚ} (ht : t < 1) :
    Reads (prog M) (Query.top s [] (QBar.ofRat t)) (.q base) := by
  have hw : winner ((Query.top s [] (QBar.ofRat t)).body (prog M)) Scope.line (QBar.ofRat t) = (1 : ℕ) := by
    rw [body_top, hb, winner_two (Scope.mem_line _) (Scope.mem_line _), ite_eq_right]
    intro h
    exact absurd (QBar.ofRat_le_ofRat.1 (Scope.mem_def.1 h).1) (not_le.2 ht)
  exact Reads.win (o := fun _ => .noval) hw (by rw [body_top, hb]; rfl) (by simp [litN, reqsE]) rfl

end Reads

/-! ## The simulation -/

theorem prog_q : prog M "q" [] = [(Scope.line, litN 1), (⟨QBar.ofRat 1, ⊤⟩, QE M)] := by
  simp [prog]

theorem prog_cnt (r : Bool) : prog M (cname r) [] = [(Scope.line, litN 0),
    (⟨QBar.ofRat 1, ⊤⟩, addE (prev (cname r)) (dE M r (nonHalt M)))] := by
  cases r <;> simp [prog, cname]

theorem floor_toNat_sub_one {t : ℚ} (ht : 1 ≤ t) : ⌊t - 1⌋.toNat + 1 = ⌊t⌋.toNat := by
  rw [Int.floor_sub_one]
  have : 1 ≤ ⌊t⌋ := Int.le_floor.2 (by exact_mod_cast ht)
  omega

theorem cfgAt_step {t : ℚ} (ht : 1 ≤ t) : cfgAt M t = M.step (cfgAt M (t - 1)) := by
  unfold cfgAt
  rw [← floor_toNat_sub_one ht]
  rfl

/-- **VIII.I, the simulation.** At every finite `t`, `q`, `a` and `b` read the machine's
instruction and counters after `⌊t⌋` steps (none when `t < 0`). In particular
`q(t) = q(⌊t⌋)`. -/
theorem simulation (hM : M.WF) (t : ℚ) : Correct M t := by
  suffices h : ∀ n : ℕ, ∀ t : ℚ, ⌊t⌋.toNat = n → Correct M t from h _ t rfl
  intro n
  induction n with
  | zero =>
    intro t ht
    by_cases h1 : 1 ≤ t
    · have : 1 ≤ ⌊t⌋ := Int.le_floor.2 (by exact_mod_cast h1)
      omega
    · have h1 := not_le.1 h1
      have hc : cfgAt M t = ⟨1, 0, 0⟩ := by unfold cfgAt; rw [ht]; rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [hc]; exact base_read (prog_q M) h1
      · rw [hc]; exact base_read (prog_cnt M false) h1
      · rw [hc]; exact base_read (prog_cnt M true) h1
  | succ n ih =>
    intro t ht
    have h1 : 1 ≤ t := by
      by_contra h
      have : ⌊t⌋ ≤ 0 := Int.floor_le_iff.2 (by push_cast; linarith)
      omega
    have ih' := ih (t - 1) (by have := floor_toNat_sub_one h1; omega)
    have hrange : 1 ≤ (cfgAt M (t - 1)).i ∧ (cfgAt M (t - 1)).i ≤ M.h :=
      M.run_range hM ⌊t - 1⌋.toNat
    have hfr : ((Query.top "q" [] (QBar.ofRat t)).frame 2 ⟨QBar.ofRat 1, ⊤⟩).c = QBar.ofRat t := rfl
    refine ⟨?_, ?_, ?_⟩
    · have := step_read (Or.inl rfl) (prog_q M) h1 ih' (ok_QE hfr)
      rwa [ev_QE hfr, sum_termV M hM (cfgAt M (t - 1)) hrange, ← cfgAt_step M h1] at this
    · have := step_read (s := cname false) (Or.inr (Or.inl rfl)) (prog_cnt M false) h1 ih'
        (ok_bin (ok_prev rfl (Or.inr (Or.inl rfl))) (ok_dE rfl false _))
      rw [addE, ev_bin, ev_prev _ rfl, orc_cnt, ev_dE rfl, Res.add_q,
        cnt_step M hM (cfgAt M (t - 1)) hrange false, ← cfgAt_step M h1] at this
      exact this
    · have := step_read (s := cname true) (Or.inr (Or.inr rfl)) (prog_cnt M true) h1 ih'
        (ok_bin (ok_prev rfl (Or.inr (Or.inr rfl))) (ok_dE rfl true _))
      rw [addE, ev_bin, ev_prev _ rfl, orc_cnt, ev_dE rfl, Res.add_q,
        cnt_step M hM (cfgAt M (t - 1)) hrange true, ← cfgAt_step M h1] at this
      exact this

/-! ## The probe -/

/-- `probe` at a finite `t` reads no value exactly when the machine is at HALT after `⌊t⌋`
steps, and 0 otherwise. -/
theorem probe_reads (hM : M.WF) (t : ℚ) :
    Reads (prog M) (Query.top "probe" [] (QBar.ofRat t))
      (if (cfgAt M t).i = M.h then .noval else .q 0) := by
  have hb : (Query.top "probe" [] (QBar.ofRat t)).body (prog M) =
      [(Scope.line, .read "gap_at_h" (.read "q" .coord))] := by
    rw [body_top]; simp [prog]
  have hw : winner ((Query.top "probe" [] (QBar.ofRat t)).body (prog M)) Scope.line
      (QBar.ofRat t) = (1 : ℕ) := by
    rw [hb, winner_singleton, ite_eq_left ⟨Scope.mem_line _, Scope.mem_line _⟩] <;> rfl
  have hrange := M.run_range hM ⌊t⌋.toNat
  have hval : evalE (orc M) ((Query.top "probe" [] (QBar.ofRat t)).frame 1 Scope.line)
      (.read "gap_at_h" (.read "q" .coord)) = gv M (QBar.ofRat (cfgAt M t).i) := by
    simp only [evalE]
    show (match orc M ⟨"q", [], QBar.ofRat t, false⟩ with
      | .num c' => orc M ⟨"gap_at_h", [], c', false⟩ | .noval => .noval | .err => .err) = _
    rw [orc_q]
    exact orc_gap M _
  have hgv : gv M (QBar.ofRat (cfgAt M t).i) = if (cfgAt M t).i = M.h then .noval else .q 0 := by
    unfold gv cfgAt
    by_cases hh : (M.run ⌊t⌋.toNat).i = M.h
    · have hn : ¬ QBar.ofRat (M.run ⌊t⌋.toNat).i ≤ QBar.ofRat (M.h - 1) := by
        rw [QBar.ofRat_le_ofRat, hh]
        linarith
      rw [ite_eq_left hh, ite_eq_right hn]
    · have hy : QBar.ofRat (M.run ⌊t⌋.toNat).i ≤ QBar.ofRat (M.h - 1) := by
        rw [QBar.ofRat_le_ofRat]
        have hi : (M.run ⌊t⌋.toNat).i + 1 ≤ M.h := by omega
        have : ((M.run ⌊t⌋.toNat).i : ℚ) + 1 ≤ M.h := by exact_mod_cast hi
        linarith
      rw [ite_eq_right hh, ite_eq_left hy]
  rw [← hgv, ← hval]
  refine Reads.win (w := 1) (orc M) hw (by rw [hb]; rfl) (fun rq hrq => ?_) rfl
  simp only [reqsE, List.mem_append, evalE, Query.frame, Query.top] at hrq
  simp only [orc_q, List.mem_singleton, List.not_mem_nil, false_or] at hrq
  rcases hrq with rfl | rfl
  · rw [orc_q]
    have hq' : ((Query.top "probe" [] (QBar.ofRat t)).frame 1 Scope.line).query
        ⟨"q", [], QBar.ofRat t, false⟩ = Query.top "q" [] (QBar.ofRat t) := by
      simp [Frame.query, Query.frame, Query.top]
    rw [hq']
    exact (simulation M hM t).1
  · rw [orc_gap]
    have hq' : ((Query.top "probe" [] (QBar.ofRat t)).frame 1 Scope.line).query
        ⟨"gap_at_h", [], QBar.ofRat (cfgAt M t).i, false⟩ =
          Query.top "gap_at_h" [] (QBar.ofRat (cfgAt M t).i) := by
      simp [Frame.query, Query.frame, Query.top]
    rw [hq']
    exact gap_reads _

/-- **VIII.I.** `probe` has no value at a finite `t` exactly when the machine has halted within
`⌊t⌋` steps. -/
theorem probe_noval_iff (hM : M.WF) (t : ℚ) :
    Reads (prog M) (Query.top "probe" [] (QBar.ofRat t)) .noval ↔
      ∃ m ≤ ⌊t⌋.toNat, (M.run m).i = M.h := by
  rw [← M.halted_within]
  have h := probe_reads M hM t
  constructor
  · intro hn
    have := Read.det hn h
    by_contra hh
    rw [cfgAt, ite_eq_right hh] at this
    exact Res.noConfusion this
  · intro hh
    rwa [cfgAt, ite_eq_left hh] at h

/-- **VIII.I.** `probe` ever reads no value exactly when the machine halts. -/
theorem probe_ever_noval_iff (hM : M.WF) :
    (∃ t : ℚ, Reads (prog M) (Query.top "probe" [] (QBar.ofRat t)) .noval) ↔
      ∃ m, (M.run m).i = M.h := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨m, -, hm⟩ := (probe_noval_iff M hM t).1 ht
    exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩
    refine ⟨m, (probe_noval_iff M hM m).2 ⟨m, ?_, hm⟩⟩
    rw [Int.floor_natCast, Int.toNat_natCast]

end TwoCounters

end Isn
