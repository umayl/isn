import IsnProofs.Swap
import IsnProofs.OneWinner
import Mathlib.Tactic.NormNum

/-!
# VIII.C. Disjointness within the initial parent

The model permits a full read of a parameterless stream with an arbitrary parent.
In this example, a shifted self-read resets that parent to the whole line, where
the two scopes overlap. This is a counterexample in the model; it does not by
itself establish that the initial query is reachable in the reference reader.
-/

namespace Isn.ParentCounterexample

open QBar

def parent : Scope := ⟨ofRat 0, ofRat 0⟩
def later : Scope := ⟨ofRat 1, ofRat 1⟩
def addOne : List Res → Res
  | [r] => Res.add r (.q 1)
  | _ => .err
def value : Expr := .op addOne [.read "s" (.lit (.q 1))]
def first : Scope × Expr := (Scope.line, value)
def second : Scope × Expr := (later, .lit (.q 7))
def p : Prog := fun s _ => if s = "s" then [first, second] else []
def p' : Prog := fun s _ => if s = "s" then [second, first] else []
def q : Query := ⟨"s", [], ofRat 0, parent, none⟩

theorem disjoint : (p "s" []).Pairwise
    (fun e f => ∀ c ∈ parent, ¬ (c ∈ e.1 ∧ c ∈ f.1)) := by
  change ([first, second] : Body Expr).Pairwise _
  simp only [List.pairwise_cons, List.mem_singleton, forall_eq]
  constructor
  · intro c hc h
    have h0 := hc.2
    have h1 := h.2.1
    exact (by norm_num : ¬ (1 : ℚ) ≤ 0) (ofRat_le_ofRat.mp (h1.trans h0))
  · simp

theorem original : Reads p q (.q 8) := by
  have h1 : Reads p ⟨"s", [], ofRat 1, Scope.line, none⟩ (.q 7) :=
    Reads.win (w := 2) (S := later) (v := .lit (.q 7)) (fun _ => .err)
      (by rw [winner_eq_winnerL]; rfl) (by simp [Query.body, p, second])
      (by simp [reqsE]) (by simp [evalE])
  refine Reads.win (w := 1) (S := Scope.line) (v := value) (fun _ => .q 7)
    (by rw [winner_eq_winnerL]; rfl) (by simp [Query.body, q, p, first]) ?_ ?_
  · intro rq hrq
    simp [value, reqsE, reqsL, evalE, Query.frame, q] at hrq
    subst rq
    simpa [Frame.query, Query.frame, q] using h1
  · norm_num [value, evalE, evalL, addOne]

theorem reordered : Reads p' q (.q 9) := by
  have h1 : Reads p' ⟨"s", [], ofRat 1, Scope.line, some 1⟩ (.q 7) :=
    Reads.win (w := 1) (S := later) (v := .lit (.q 7)) (fun _ => .err)
      (by rw [winner_eq_winnerL]; rfl) (by simp [Query.body, p', second])
      (by simp [reqsE]) (by simp [evalE])
  have h2 : Reads p' ⟨"s", [], ofRat 1, Scope.line, none⟩ (.q 8) := by
    refine Reads.win (w := 2) (S := Scope.line) (v := value) (fun _ => .q 7)
      (by rw [winner_eq_winnerL]; rfl) (by simp [Query.body, p', first]) ?_ ?_
    · intro rq hrq
      simp [value, reqsE, reqsL, evalE, Query.frame] at hrq
      subst rq
      simpa [Frame.query, Query.frame] using h1
    · norm_num [value, evalE, evalL, addOne]
  refine Reads.win (w := 2) (S := Scope.line) (v := value) (fun _ => .q 8)
    (by rw [winner_eq_winnerL]; rfl) (by simp [Query.body, q, p', first]) ?_ ?_
  · intro rq hrq
    simp [value, reqsE, reqsL, evalE, Query.frame, q] at hrq
    subst rq
    simpa [Frame.query, Query.frame, q] using h2
  · norm_num [value, evalE, evalL, addOne]

/-- Initial-parent disjointness does not ensure equal readings in the model. -/
theorem parent_disjoint_not_sufficient :
    (∀ args, (p' "s" args).Perm (p "s" args)) ∧
    (∀ t, t ≠ "s" → p' t = p t) ∧
    (∀ args, (p "s" args).Pairwise
      (fun e f => ∀ c ∈ parent, ¬ (c ∈ e.1 ∧ c ∈ f.1))) ∧
    q.upto = none ∧ Reads p q (.q 8) ∧ ¬ Reads p' q (.q 8) := by
  refine ⟨?_, ?_, ?_, rfl, original, ?_⟩
  · intro args
    exact List.Perm.swap first second []
  · intro t ht
    funext args
    simp [p, p', ht]
  · intro args
    exact disjoint
  · intro h
    have heq := Read.det reordered h
    have : (9 : ℚ) = 8 := QBar.ofRat_inj.mp (Res.num.inj heq)
    norm_num at this

end Isn.ParentCounterexample
