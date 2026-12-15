import MarkRate
namespace SatReview.Gen.Hist
open Names
variable {v u : Nat}
theorem subSuccessive (x y z : Nat) : x-(y+z) = x-y-z := by
  induction z with
  | zero => rfl
  | succ z ih => exact congrArg Nat.pred ih

theorem smallSubZero {x y : Nat} (h : x ≤ y) : x-y = 0 := by
  cases Nat.le.dest h with
  | intro k e =>
    rw [← e,subSuccessive]
    have self : x-x = 0 := Rank.subtractPrefix x 0
    rw [self]
    clear e
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg Nat.pred ih

theorem belowSub {a b x : Nat} (h : a ≤ b+x) : a-b ≤ x := by
  cases Nat.lt_or_ge a b with
  | inl e => rw [smallSubZero (Nat.le_of_lt e)]; exact Nat.zero_le _
  | inr e => exact plusCancel (a := b) (by rw [widthSplit e]; exact h)

theorem addExcess (a b : Nat) : a ≤ b+(a-b) := by
  cases Nat.lt_or_ge a b with
  | inl l => exact Nat.le_trans (Nat.le_of_lt l) (Nat.le_add_right _ _)
  | inr l => rw [widthSplit l]; exact Nat.le_refl _

theorem dropStep (h : v ≤ u) (x : Nat) :
    square (x-v) + 2*x*v ≤ square x + square u := by
  have l : x-v ≤ delta x v := by
    rw [delta]
    cases Nat.lt_or_ge v x with
    | inl t => rw [if_neg (Nat.not_le_of_gt t)]; exact Nat.le_refl _
    | inr t => rw [smallSubZero t]; exact Nat.zero_le _
  have e : square x + square v = square (delta x v) + 2*x*v := by
    rw [Rank.reassoc,twiceN,Nat.add_comm (square (delta _ _))]
    exact (gapBalance x v).trans (by rw [Nat.mul_comm v x])
  exact Nat.le_trans (Nat.add_le_add_right (squareLe l) _)
    (Nat.le_trans (Nat.le_of_eq e.symm) (Nat.add_le_add_left (squareLe h) _))

theorem riseStep (h : v ≤ u) (x : Nat) :
    square (x+(u-v)) + 2*x*v ≤ square x + square u + 2*x*u := by
  rw [sqPlus,← Rank.reassoc,Nat.add_assoc (square x + _),← Nat.mul_add,cancelSub h]
  exact Nat.add_le_add_right (Nat.add_le_add_left (squareLe (Nat.sub_le _ _)) _) _

def excessSq (u v n k : Nat) := square (u*k - v*n)

theorem oneMore (h : v ≤ u) (n k : Nat) (b : Bool) :
    let x := u*k-v*n
    excessSq u v (n+1) (k+bit b) + 2*x*v ≤
      (excessSq u v n k + square u) + (2*x*u)*bit b := by
  dsimp only
  let a := u*k
  let c := v*n
  cases b with
  | false =>
    have r : excessSq u v (n+1) (k+bit false) = square ((a-c)-v) := by
      rw [excessSq,Nat.mul_succ,subSuccessive]; rfl
    rw [r]
    exact dropStep h (a-c)
  | true =>
    have t : a+u ≤ (c+v)+((a-c)+(u-v)) := by
      rw [swapPair,widthSplit h]
      exact Nat.add_le_add_right (addExcess _ _) _
    have l : excessSq u v (n+1) (k+bit true) ≤ square ((a-c)+(u-v)) := by
      rw [excessSq,Nat.mul_succ v,show bit true = 1 from rfl,Nat.mul_succ u]
      exact squareLe (belowSub t)
    exact Nat.le_trans (Nat.add_le_add_right l _) (by
      rw [show bit true = 1 from rfl,Nat.mul_one]; exact riseStep h (a-c))
#print axioms subSuccessive
#print axioms smallSubZero
#print axioms belowSub
#print axioms addExcess
#print axioms dropStep
#print axioms riseStep
#print axioms oneMore
end SatReview.Gen.Hist
