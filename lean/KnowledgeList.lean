import KnowledgePair
namespace SatReview.Gen.Hist.VM.Knowledge
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {c i j k : Nat} {a : Env} {es fs gs : Table}
theorem toEvery {α : Type} (f : α → Prop) (xs : List α) (p : ∀ x, x ∈ xs → f x) :
    Every f xs := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih => exact ⟨p _ (.head _),ih (fun y hy => p _ (.tail x hy))⟩
theorem fromEvery {α : Type} {f : α → Prop} {xs : List α} (p : Every f xs) :
    ∀ x, x ∈ xs → f x := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons x xs ih =>
    intro y hy
    cases hy with
    | head => exact p.left
    | tail _ e => exact ih p.right y e
theorem signs (xs : Signals) (u : knows a es xs) (n : Nat) :
    knows a es (signsFor xs n) := by
  have b := everyEnum (toEvery (fun y : Aux => Known a es y.id) xs u)
  apply fromEvery (f:=fun y : Aux => Known a es y.id)
  unfold signsFor
  apply everyMap b
  intro p h
  cases digit n p.fst <;> exact h
theorem forStep {α : Type} {p : α → Build Unit 0} (u : ∀ x, Logged (p x))
    (x : α) (xs : List α) (i : Nat) :
    (forLog (xs:=x::xs) u i).gates =
      (u x i).gates ++ (forLog (xs:=xs) u (p x i).next).gates := by
  have e : (forLog (xs:=x::xs) u i).gates =
      ((u x i).gates ++ (forLog (xs:=xs) u (p x i).next).gates) ++ [] := rfl
  rw [e,Tile.emptyRight]
def lit (p : Nat × Aux) (w : Bits) := if w.getD p.fst false then p.snd else inv p.snd
def action (x : Aux) (w : Bits) (p : Nat × Aux) :=
  seqB (emitA (inv x) (inv Gen.root) (lit p w)) fun _ =>
    emitA x Gen.root (inv (lit p w))
def actionLog (x : Aux) (w : Bits) (p : Nat × Aux) : Logged (action x w p) :=
  seqLog (emitLog _ _ _) (fun _ => emitLog _ _ _)
def actions (x : Aux) (w : Bits) (ps : List (Nat × Aux)) (i : Nat) :=
  (forLog (xs:=ps) (actionLog x w) i).gates
theorem unroll (x : Aux) (w : Bits) (p : Nat × Aux) (ps : List (Nat × Aux)) (i : Nat) :
    actions x w (p::ps) i = pair x (lit p w) ++ actions x w ps i :=
  forStep (actionLog x w) p ps i
#print axioms toEvery
#print axioms fromEvery
#print axioms signs
#print axioms forStep
#print axioms unroll
end SatReview.Gen.Hist.VM.Knowledge
