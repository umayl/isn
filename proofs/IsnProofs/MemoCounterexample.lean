import IsnProofs.Termination
import Mathlib.Tactic.NormNum

namespace Isn.MemoCounterexample

open QBar

/-!
The abstract expression language accepts a call with no value arguments even when
the target stream has no inputs. Unlike a `.read`, that call inherits the clip.
The reference reader does not make that distinction for a no-input stream.

This example concerns distinct `Query` states in the abstract model, not the
reference reader's memo keys (which the model does not define).
-/

def scope (i : ℕ) : Scope := ⟨ofRat (-1), ofRat (6 - i)⟩

def recursive : Expr :=
  .op (fun _ => .q 0) [.read "s" .coord, .call "s" []]

def body : Body Expr :=
  [(scope 1, .lit (.q 0)), (scope 2, recursive), (scope 3, recursive),
   (scope 4, recursive), (scope 5, recursive)]

def prog : Prog := fun s args => if s = "s" ∧ args = [] then body else []
def start : Name → List Res → ℚ := fun _ _ => -1
def dep : Name → Name → Prop := fun _ _ => False

theorem request_same {q : Query} {w : ℕ} {S : Scope} {v : Expr} {o : Req → Res}
    (hv : (q.body prog)[w - 1]? = some (S, v)) {rq : Req}
    (hrq : rq ∈ reqsE o (q.frame w S) v) : (q.frame w S).IsSame rq := by
  have hm : (S, v) ∈ prog q.s q.args := by
    have hm := List.mem_of_getElem? hv
    unfold Query.body at hm
    split at hm
    · exact hm
    · exact List.mem_of_mem_take hm
  have hs : q.s = "s" ∧ q.args = [] := by
    by_contra h
    simp [prog, h] at hm
  simp [prog, hs.1, hs.2, body] at hm
  rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · simp [reqsE] at hrq
  all_goals
    simp [recursive, reqsE, reqsL, evalE, evalL] at hrq
    rcases hrq with rfl | rfl <;> simp [Frame.IsSame, Query.frame, hs]

theorem assumptions : Hyp prog dep start 1 := by
  refine ⟨?_, by norm_num, ?_⟩
  · exact ⟨fun a => Acc.intro a (fun _ h => False.elim h)⟩
  · intro q w S v o _ hv _ rq hrq
    have hs := request_same hv hrq
    exact ⟨fun h => (h hs.1).elim, fun _ => Or.inl hs⟩

theorem selfStep_args_unchanged {q q' : Query} (h : SelfStep prog q q') : q'.args = q.args := by
  obtain ⟨w, S, v, o, _, hv, _, rq, hrq, _, rfl⟩ := h
  exact (request_same hv hrq).2.1

theorem entry_cap : ∀ s args, (prog s args).length ≤ 5 := by
  intro s args
  simp [prog, body]
  split <;> simp

open Classical in
noncomputable def oracle (fr : Frame) : Req → Res := fun rq =>
  if h : ∃ r, Reads prog (fr.query rq) r then h.choose else .noval

theorem oracle_truthful (fr : Frame) (v : Expr) : Truthful prog fr v (oracle fr) := by
  classical
  intro rq _ r hr
  have h : ∃ r, Reads prog (fr.query rq) r := ⟨r, hr⟩
  simp only [oracle, dite_eq_left h]
  exact Read.det h.choose_spec hr

def parent (h : ℕ) : Scope :=
  if h = 0 then Scope.line else ⟨ofRat (-1), ofRat h⟩

def query (m h : ℕ) : Query :=
  ⟨"s", [], ofRat (-1), parent h, if m = 5 then none else some m⟩

theorem request_step {q : Query} {w : ℕ} {S : Scope} (inherit : Bool)
    (hs : q.s = "s") (hw : winner (q.body prog) q.P q.c = w)
    (hv : (q.body prog)[w - 1]? = some (S, recursive)) :
    SelfStep prog q ((q.frame w S).query ⟨"s", [], q.c, inherit⟩) := by
  refine ⟨w, S, recursive, oracle (q.frame w S), hw, hv,
    oracle_truthful _ _, ⟨"s", [], q.c, inherit⟩, ?_, hs.symm, rfl⟩
  cases inherit <;> simp [recursive, reqsE, reqsL, evalE, evalL, Query.frame]

macro "prove_edge" m:num h:num inherit:ident : tactic =>
  `(tactic| (
    have edge := request_step (q := query $m $h) (w := $m) (S := scope $m) $inherit rfl
      (by
        rw [winner_eq_winnerL]
        change winnerL (parent $h) (ofRat (-1)) (body.take $m) = some $m
        norm_num [winnerL, parent, body, scope, Scope.mem_def, Scope.line] <;> decide)
      (by rfl)
    norm_num [query, parent, Frame.query, Query.frame, scope, Scope.inter, Scope.line] at edge ⊢
    exact edge))

def nodes : List Query :=
  [query 4 0, query 4 1,
   query 3 0, query 3 1, query 3 2,
   query 2 0, query 2 1, query 2 2, query 2 3,
   query 1 0, query 1 1, query 1 2, query 1 3, query 1 4]

def Reach := Relation.TransGen (SelfStep prog) (query 5 0)

theorem nodes_reachable : ∀ q ∈ nodes, Reach q := by
  have a40 : Reach (query 4 0) := .single (by prove_edge 5 0 false)
  have a41 : Reach (query 4 1) := .single (by prove_edge 5 0 true)
  have a30 : Reach (query 3 0) := .tail a40 (by prove_edge 4 0 false)
  have a31 : Reach (query 3 1) := .tail a41 (by prove_edge 4 1 true)
  have a32 : Reach (query 3 2) := .tail a40 (by prove_edge 4 0 true)
  have a20 : Reach (query 2 0) := .tail a30 (by prove_edge 3 0 false)
  have a21 : Reach (query 2 1) := .tail a31 (by prove_edge 3 1 true)
  have a22 : Reach (query 2 2) := .tail a32 (by prove_edge 3 2 true)
  have a23 : Reach (query 2 3) := .tail a30 (by prove_edge 3 0 true)
  have a10 : Reach (query 1 0) := .tail a20 (by prove_edge 2 0 false)
  have a11 : Reach (query 1 1) := .tail a21 (by prove_edge 2 1 true)
  have a12 : Reach (query 1 2) := .tail a22 (by prove_edge 2 2 true)
  have a13 : Reach (query 1 3) := .tail a23 (by prove_edge 2 3 true)
  have a14 : Reach (query 1 4) := .tail a20 (by prove_edge 2 0 true)
  intro q hq
  simp only [nodes, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals assumption

deriving instance DecidableEq for Query

theorem nodes_distinct : nodes.Nodup := by decide

theorem nodes_count : nodes.length = 14 := by rfl

theorem root_bound : (rho start 1 (query 5 0) + 1) * (5 + 1) = 12 := by
  norm_num [rho, start, query]

/-- Fourteen distinct strict self-read descendants despite the claimed bound of twelve.
This is a counterexample for model queries, not for the reference reader's memo keys. -/
theorem distinct_query_counterexample :
    Hyp prog dep start 1 ∧
    (∀ s args, (prog s args).length ≤ 5) ∧
    (∀ q q', SelfStep prog q q' → q'.args = q.args) ∧
    nodes.Nodup ∧ (∀ q ∈ nodes, Reach q) ∧
    (rho start 1 (query 5 0) + 1) * (5 + 1) < nodes.length := by
  refine ⟨assumptions, entry_cap, fun _ _ => selfStep_args_unchanged,
    nodes_distinct, nodes_reachable, ?_⟩
  rw [root_bound, nodes_count]
  decide

#print axioms distinct_query_counterexample

end Isn.MemoCounterexample
