import ChargeFlip
namespace SatReview.Gen.Hist
open Names
theorem sumScaleRight (f : Nat → Nat) (m n : Nat) :
    sumFirst (fun i => f i*m) n = sumFirst f n*m := by
  have h := sumCongr (fun i => f i*m) (fun i => m*f i) n (fun i _ => Nat.mul_comm _ _)
  exact h.trans ((scaleSum f m n).trans (Nat.mul_comm _ _))

theorem gapBalance (a b : Nat) : a*a+b*b = b*a+a*b + square (delta a b) := by
  have f (x y : Nat) : x*x+(x+y)*(x+y) = (x+y)*x + x*(x+y) + square y := by
    unfold square
    rw [Rank.addProduct x y (x+y),Nat.mul_add y,← Nat.add_assoc (x*(x+y)),
      ← Nat.add_assoc (x*x),← Nat.add_assoc (x*x),Nat.add_right_comm (x*x),Rank.addProduct x y x]
  cases deltaSplit a b with
  | inl e =>
    have u := f a (delta a b)
    rw [e] at u
    exact u
  | inr e =>
    have u := f b (delta a b)
    rw [e,Nat.add_comm (b*b),Nat.add_comm (a*b)] at u
    exact u

def transfer (w : Coeff) (d n k t : Nat) (u : Draw) :=
  let a := rowSide w d u t true
  let b := rowSide w d u t false
  (b*a+a*b)*(sumEnergy w d n u)^k

theorem totalPaid (w : Coeff) (d n k t : Nat) (u : Draw) :
    sumFirst (fun i => paidAt w d n k i t u) d =
    transfer w d n k t u + square (rowGap w d u t)*(sumEnergy w d n u)^k := by
  unfold paidAt credit
  rw [sumScaleRight,addSums,sumScaleRight,sumScaleRight]
  let a := rowSide w d u t true
  let b := rowSide w d u t false
  exact congrArg (fun x => x*(sumEnergy w d n u)^k) (gapBalance a b) |>.trans (Rank.addProduct _ _ _)

theorem totalOwed (w : Coeff) (d n k t : Nat) (u : Draw) :
    sumFirst (fun i => owedAt w d n k i t u) d =
    transfer w d n k t u + coeffSize d w*billPower k (rowGap w d u t) (sumEnergy w d n u) := by
  unfold owedAt allowed credit
  rw [addSums,sumScaleRight,sumScaleRight,addSums,sumScaleRight,sumScaleRight]
  rfl

#print axioms sumScaleRight
#print axioms gapBalance
#print axioms totalPaid
#print axioms totalOwed
end SatReview.Gen.Hist
