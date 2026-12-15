import TreeRows
namespace SatReview.Gen.Hist
open Names
variable {α β : Type} {m n k l : Nat}

theorem bindActual {p : Build α k} {q : α → Build β l}
    (u : boundedRows p m) (v : ∀ i, (q (p i).value (p i).next).rows.length ≤ n) :
    boundedRows (seqB p q) (m+n) := by
  intro i
  have e : (seqB p q i).rows = (p i).rows ++ (q (p i).value (p i).next).rows := rfl
  rw [e,rowLen]
  exact Nat.add_le_add (u _) (v i)

theorem bindValue {p : Build α k} {q : α → Build β l}
    (u : boundedRows p m) (v : ∀ i, boundedRows (q (p i).value) n) :
    boundedRows (seqB p q) (m+n) := bindActual u (fun i => v i _)

theorem specialRows (xs : List α) :
    boundedRows (eachA (fun _ => special) xs) xs.length := by
  have e := eachRows (m:=1) (f:=fun _ => special) (fun _ _ => Nat.le_refl _) xs
  rw [Nat.one_mul] at e
  exact e

theorem eachLength (f : α → Build β 0) (xs : List α) (i : Nat) :
    (eachA f xs i).value.length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ (ih (f x i).next)

theorem columnRows (r : Nat) (xs : Signals) (data : Nat → Nat) :
    boundedRows (eachA (column r xs data) (List.range r)) (9*xs.length*r) := by
  have h (j : Nat) : boundedRows (column r xs data j) (9*xs.length) := by
    unfold column
    apply limitRows (treeRows _ _ _)
    rw [mapLen,enumLength]
    exact Nat.le_refl _
  have u := eachRows h (List.range r)
  rw [rangeSize] at u
  exact u

theorem emitRows (x y z : Aux) : boundedRows (emitA x y z) 1 := fun _ => Nat.le_refl _

def selectorSize (r : Nat) := 2^r + (9*2^r+(1+(1+(9*2^r*r+9*2^r*r))))

theorem selectionRows (r : Nat) (data : List Nat) : boundedRows (selection r data) (selectorSize r) := by
  have e := specialRows (List.range (2^r))
  rw [rangeSize] at e
  unfold selection selectorSize
  apply bindValue e
  intro i
  let p := eachA (fun _ => special) (List.range (2^r)) i
  have eq : p.value.length = 2^r := (eachLength _ _ i).trans (rangeSize _)
  have t := treeRows r true p.value
  have a := columnRows r p.value (fun j => j)
  have b := columnRows r p.value (fun j => data.getD j 0)
  rw [eq] at t a b
  apply bindRows t
  intro _
  apply bindRows (emitRows _ _ _)
  intro _
  apply bindRows (emitRows _ _ _)
  intro _
  apply bindRows a
  intro _
  exact returnRows b

#print axioms bindActual
#print axioms bindValue
#print axioms specialRows
#print axioms eachLength
#print axioms columnRows
#print axioms emitRows
#print axioms selectionRows
end SatReview.Gen.Hist
