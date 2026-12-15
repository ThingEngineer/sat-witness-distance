import WideSearch
namespace SatReview.Gen.Hist
open Names
variable {α β : Type} {m n k l i : Nat}
theorem rowLen (xs ys : Rows) : (xs ++ ys).length = xs.length+ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => rw [List.cons_append,List.length_cons,ih,List.length_cons,Nat.succ_add]

def boundedRows (p : Build α k) (m : Nat) := ∀ i, (p i).rows.length ≤ m

theorem limitRows {p : Build α k} (h : boundedRows p m) (e : m ≤ n) :
    boundedRows p n := fun i => Nat.le_trans (h i) e

theorem bindRows {p : Build α k} {q : α → Build β l}
    (u : boundedRows p m) (v : ∀ x, boundedRows (q x) n) :
    boundedRows (seqB p q) (m+n) := by
  intro i
  have e : (seqB p q i).rows = (p i).rows ++ (q (p i).value (p i).next).rows := rfl
  rw [e,rowLen]
  exact Nat.add_le_add (u _) (v _ _)

theorem returnRows {p : Build α k} {f : α → β} (u : boundedRows p m) :
    boundedRows (seqB p (fun x => done (f x))) m :=
  bindRows (n:=0) u (fun _ _ => Nat.le_refl _)

theorem resetRows {p : Build α k} {h : k = l} (u : boundedRows p m) :
    boundedRows (resetCost p h) m := u

theorem stepRows {p : Nat → α → Build α k} {x : α} (h : ∀ j a, boundedRows (p j a) m) :
    boundedRows (steps p x n) (m*n) := by
  induction n with
  | zero => exact fun _ => Nat.le_refl _
  | succ n ih =>
    rw [steps,Nat.mul_succ m n]
    exact bindRows ih (h n)

theorem eachRows {f : α → Build β 0} (h : ∀ a, boundedRows (f a) m) (xs : List α) :
    boundedRows (eachA f xs) (m*xs.length) := by
  induction xs with
  | nil => exact fun _ => Nat.le_refl _
  | cons x xs ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,eachA]
    exact bindRows (h x) (fun _ => returnRows ih)

theorem enumLength (xs : List α) : xs.enum.length = xs.length := by
  have e (ys : List α) (k : Nat) : (ys.enumFrom k).length = ys.length := by
    induction ys generalizing k with
    | nil => rfl
    | cons _ _ ih => exact congrArg Nat.succ (ih (k+1))
  exact e _ 0

theorem mapLen (xs : List α) (f : α → β) : (xs.map f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

#print axioms rowLen
#print axioms limitRows
#print axioms bindRows
#print axioms returnRows
#print axioms resetRows
#print axioms stepRows
#print axioms eachRows
#print axioms enumLength
#print axioms mapLen
end SatReview.Gen.Hist
