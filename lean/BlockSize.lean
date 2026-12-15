import CoreSize
namespace SatReview.Gen.Hist
open Names
theorem pairRowsBound {m : Nat} {f : Aux → Aux → Build Aux 0}
    (l : ∀ x y, boundedRows (f x y) m) (xs ys : Signals) :
    boundedRows (pairsOf f xs ys) (m*(xs.length*ys.length)) := by
  have e := eachRows (fun x => eachRows (l x) ys) xs
  rw [Rank.reassoc,Nat.mul_comm ys.length] at e
  exact returnRows (f:=List.join) e

theorem productRows (xs ys : Signals) :
    boundedRows (pairsOf timesRel xs ys) (28*(xs.length*ys.length)) :=
  pairRowsBound (f:=timesRel) (fun _ _ _ => Nat.le_refl 28) xs ys

theorem terminalRows (xs ys : Signals) :
    boundedRows (patch xs ys) (6*(xs.length*ys.length)) :=
  pairRowsBound (f:=term) (fun _ _ _ => Nat.le_refl 6) xs ys

theorem foldRows (p : Build Aux 0) (xs : Signals) (i : Nat) :
    (foldAnd p xs i).rows.length = (p i).rows.length + 7*xs.length := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    let q := fun z => majority z x (inv root) false
    have e : (seqB p q i).rows.length = (p i).rows.length + 7 := rowLen _ _
    have g : foldAnd p (x::xs) i = foldAnd (seqB p q) xs i := rfl
    rw [g,ih,e,List.length_cons,Nat.mul_succ,Nat.add_right_comm,Nat.add_assoc]

theorem indicatorRows (xs : Signals) : boundedRows (indicator xs) (7*xs.length) := by
  intro i
  cases xs with
  | nil => exact Nat.le_refl _
  | cons x xs =>
    have e : (indicator (x::xs) i).rows.length = 0+7*xs.length := foldRows (done x) xs i
    rw [e,Nat.zero_add,List.length_cons,Nat.mul_succ]
    exact Nat.le_add_right _ _

theorem writeRowsBound (out : Signals) (x : Aux) (ys : List Bool) :
    boundedRows (writeRow out x ys) (2*out.length) := by
  unfold writeRow forA
  apply returnRows
  rw [← enumLength out]
  apply eachRows
  intro _ _
  exact Nat.le_refl 2

theorem takeUpper (xs : Signals) (n : Nat) : (xs.take n).length ≤ n := by
  induction n generalizing xs with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons _ xs => exact Nat.succ_le_succ (ih xs)

def fixedSize (b : Block) :=
  blockWidth b + (7*b.width+2*blockWidth b)*b.rows.length

theorem fixedRows (b : Block) (xs : Signals) :
    boundedRows (fixedTable (xs.take b.width) b) (fixedSize b) := by
  unfold fixedTable fixedSize
  apply bindValue (specialRows _)
  intro i
  apply returnRows
  unfold forA
  apply returnRows
  rw [← enumLength b.rows]
  apply eachRows
  intro iy
  apply bindRows
  · apply limitRows (indicatorRows _)
    unfold signsFor
    rw [mapLen,enumLength]
    exact Nat.mul_le_mul_left _ (takeUpper _ _)
  · intro x
    apply limitRows (writeRowsBound _ _ _)
    rw [eachLength]
    exact Nat.le_refl _

#print axioms pairRowsBound
#print axioms productRows
#print axioms terminalRows
#print axioms foldRows
#print axioms indicatorRows
#print axioms writeRowsBound
#print axioms takeUpper
#print axioms fixedRows
end SatReview.Gen.Hist
