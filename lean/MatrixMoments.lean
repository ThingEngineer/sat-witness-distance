import RowMoment
namespace SatReview.Gen.Hist
open Names
variable {d n K : Nat} {w : Coeff}

theorem rawZero (w : Coeff) (d n : Nat) : rawMoment w d n 0 = cardinal (matrixSpace d n) := rfl

theorem momentBound (h : direction d K w) (n k : Nat) (l : k ≤ n) :
    rawMoment w d n k ≤ (5*(n*coeffSize d w))^k * cardinal (matrixSpace d n) := by
  induction k with
  | zero => rw [Nat.pow_zero,Nat.one_mul]; exact Nat.le_refl _
  | succ k ih =>
    have u := Nat.le_of_succ_le l
    have e : n+4*k ≤ 5*n := by
      rw [Nat.succ_mul 4,Nat.add_comm (4*n)]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ u) n
    have q := Nat.mul_le_mul_left (coeffSize d w) e
    rw [Nat.mul_comm (coeffSize d w) (5*n),Rank.reassoc 5] at q
    have v := Nat.le_trans (powerRecurrence h n k).left (Nat.mul_le_mul q (ih u))
    rw [Nat.pow_succ,Nat.mul_comm _ (5*(n*coeffSize d w)),Rank.reassoc (5*(n*coeffSize d w))]
    exact v

def rowSquare (w : Coeff) (d : Nat) (z : Nat → Bool) :=
  square (projection (fun i _ => z i) d w 0)

theorem singleMoment (w : Coeff) (d k : Nat) :
    rawMoment w d 1 k = (rowCount d).total (fun z => (rowSquare w d z)^k) := by
  let p := fun z : Nat → Bool => pushSeq z (fun _ _ => false)
  have e (z : Nat → Bool) : sumEnergy w d 1 (p z) = rowSquare w d z := Nat.zero_add _
  exact totalEq (rowCount d) (fun z => (sumEnergy w d 1 (p z))^k) _
    (fun z => congrArg (fun a => a^k) (e z))

theorem secondExact (h : direction d K w) :
    (rowCount d).total (rowSquare w d) = coeffSize d w * cardinal (rowCount d) := by
  have u := (powerRecurrence h 1 0).right rfl
  rw [Nat.mul_zero,Nat.add_zero,Nat.mul_one,singleMoment,rawZero] at u
  have e (z : Nat → Bool) : (rowSquare w d z)^1 = rowSquare w d z := Nat.one_mul _
  rw [totalEq _ _ _ e] at u
  exact u

theorem fourthUpper (h : direction d K w) :
    (rowCount d).total (fun z => square (rowSquare w d z)) ≤
      5*(square (coeffSize d w)*cardinal (rowCount d)) := by
  have u := (powerRecurrence h 1 1).left
  rw [singleMoment,singleMoment,Nat.mul_one,Nat.mul_comm (coeffSize d w) 5] at u
  have e (z : Nat → Bool) : (rowSquare w d z)^1 = rowSquare w d z := Nat.one_mul _
  have f (z : Nat → Bool) : (rowSquare w d z)^2 = square (rowSquare w d z) :=
    congrArg (fun a => a*rowSquare w d z) (e z)
  rw [totalEq _ _ _ f,totalEq _ _ _ e,secondExact h,Rank.reassoc 5,
    ← Rank.reassoc (coeffSize d w)] at u
  exact u

#print axioms rawZero
#print axioms momentBound
#print axioms singleMoment
#print axioms secondExact
#print axioms fourthUpper
end SatReview.Gen.Hist
