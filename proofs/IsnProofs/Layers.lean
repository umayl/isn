import IsnProofs.Defs

/-!
# VIII.E. Layers

**Claim.** Write `E ++ F` for the body `E` followed by the body `F`. Then
`w_{E ++ F}(c) = |E| + w_F(c)` if `w_F(c)` exists, and `w_E(c)` otherwise. A later layer
changes which entry wins only where it covers. Readings elsewhere can change only through
reads of the coordinates it covers. A stream built in layers reads the same however they are
grouped.
-/

namespace Isn

section Winners

variable {V : Type*}

/-- **VIII.E, the winner formula.** -/
theorem winner_layer (E F : Body V) (P : Scope) (c : QBar) :
    winner (E ++ F) P c =
      match winner F P c with
      | some w => ((E.length + w : ℕ) : WithBot ℕ)
      | none => winner E P c := by
  rcases winner_cases F P c with h | ⟨w, h⟩
  · rw [winner_append_of_bot h, h]
  · rw [winner_append_of_coe h, h]

/-- Same-coordinate reads see prefixes of the same concatenation: the prefix before the
winner `|E| + w` of `E ++ F` is `E` followed by the prefix of `F` before `w`. -/
theorem layer_prefix (E F : Body V) {w : ℕ} (hw : 1 ≤ w) :
    (E ++ F).take (E.length + w - 1) = E ++ F.take (w - 1) := by
  rw [show E.length + w - 1 = E.length + (w - 1) by omega, List.take_append,
    List.take_of_length_le (by omega), Nat.add_sub_cancel_left]

/-- A layer that does not cover `c` inside `P` keeps the covering entries at `c`. -/
theorem layer_sameAt {E F : Body V} {P : Scope} {c : QBar} (hP : c ∈ P)
    (h : winner F P c = ⊥) : SameAt c E (E ++ F) := by
  have hF : covering c F = [] := (winner_covering hP).1.1 h
  unfold SameAt
  rw [covering_append, hF, List.append_nil]

/-- **VIII.E, winners.** A later layer changes which entry wins only where it covers: where it
does not, the same entry wins, and so does every same-coordinate read beneath it. -/
theorem layer_same_entry (E F : Body V) (P : Scope) {c : QBar} (h : winner F P c = ⊥)
    (n : ℕ) : nestedEntry P c n E = nestedEntry P c n (E ++ F) :=
  SameAt.nestedEntry n fun hP => layer_sameAt hP h

end Winners

/-! ## Readings -/

/-- The program with the layer `F` added after every body of `s`. -/
def layer (p : Prog) (s : Name) (F : List Res → Body Expr) : Prog :=
  fun t args => if t = s then p t args ++ F args else p t args

/-- The read `q` is a read of `s` at a coordinate the layer covers. -/
def InLayer (s : Name) (F : List Res → Body Expr) (q : Query) : Prop :=
  q.s = s ∧ winner (F q.args) q.P q.c ≠ ⊥

theorem layer_sameAt_read {p : Prog} {s : Name} {F : List Res → Body Expr} {q : Query}
    (hq : ¬ InLayer s F q) (hm : q.c ∈ q.P) :
    SameAt q.c (p q.s q.args) (layer p s F q.s q.args) := by
  unfold layer
  split_ifs with hs
  · exact layer_sameAt hm (not_not.1 fun h => hq ⟨hs, h⟩)
  · exact SameAt.refl _ _

/-- **VIII.E, readings.** Readings where the layer does not cover can change only through
reads of the coordinates it covers: a reading that reads `s` nowhere the layer covers is the
same with and without the layer. -/
theorem layer_read {p : Prog} {s : Name} {F : List Res → Body Expr} {G : Query → Prop}
    (hGq : GuardOK G) (hG : ∀ q, G q → ¬ InLayer s F q)
    {q : Query} (hq : ¬ InLayer s F q) (hup : q.upto = none) {r : Res} :
    Read p G q r ↔ Read (layer p s F) G q r := by
  constructor
  · exact fun h => Read.sim_sameAt hGq (fun q hg _ hm => layer_sameAt_read (hG q hg) hm) h
      (corr_top hup fun hm => layer_sameAt_read hq hm)
  · exact fun h => Read.sim_sameAt hGq
      (fun q hg _ hm => (layer_sameAt_read (hG q hg) hm).symm) h
      (corr_top hup fun hm => (layer_sameAt_read hq hm).symm)

/-- **VIII.E, grouping.** Layers stacked one after another are the layer of their
concatenation. -/
theorem layer_layer (p : Prog) (s : Name) (F G : List Res → Body Expr) :
    layer (layer p s F) s G = layer p s fun a => F a ++ G a := by
  funext t args
  unfold layer
  split_ifs <;> simp [List.append_assoc]

/-- **VIII.E, associativity.** A stream built in layers reads the same however they are
grouped: `(E ++ F) ++ G` and `E ++ (F ++ G)` have the same readings. -/
theorem layers_assoc (p : Prog) (s : Name) (F G : List Res → Body Expr) (q : Query) (r : Res) :
    Reads (layer (layer p s F) s G) q r ↔ Reads (layer p s fun a => F a ++ G a) q r := by
  rw [layer_layer]

/-! ## Blocks -/

section Blocks

variable {K W : Type*} [DecidableEq K]

/-- For blocks, the formula holds key by key: `F_k` of `E ++ F` is `F_k` of `E` followed by
`F_k` of `F`. -/
theorem flat_winner_layer (E F : Body (Block K W)) (P : Scope) (k : K) (c : QBar) :
    winner (flat (E ++ F) P k) P c =
      match winner (flat F P k) P c with
      | some w => (((flat E P k).length + w : ℕ) : WithBot ℕ)
      | none => winner (flat E P k) P c := by
  rw [flat_append]
  exact winner_layer _ _ _ _

end Blocks

end Isn
