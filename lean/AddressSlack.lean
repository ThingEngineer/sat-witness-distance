import ErrorSchedule
namespace SatReview.Gen.Hist.Walsh
open Names
-- The address-fit test by itself implies enough room for the error estimate.
def scaleCost (q : Chance) := (16*1260)*(roundsFactor q + roundsFactor q)

theorem sideLarge (q : Chance) : scaleCost q ≤ square (sideLength q) := by
  let k := markScale q
  let a := (72*2)*8
  have u : sideLength q = k*a := Rank.reassoc _ _ _
  have v : scaleCost q = ((16*1260)*(2*2))*k := by
    rw [scaleCost,roundsFactor,← twiceN,Rank.reassoc (16*1260) (2*2),Rank.reassoc 2 2]
  have e := Nat.mul_le_mul_left k (markPos q)
  rw [Nat.mul_one] at e
  rw [v,square,u,mulPair k a k a,Nat.mul_comm (k*k)]
  exact Nat.mul_le_mul (by decide : (16*1260)*(2*2) ≤ a*a) e

theorem widthPositive (d : Nat) : 0 < addressWidth d := by
  cases h : addressWidth d with
  | succ j => exact Nat.zero_lt_succ _
  | zero =>
    have l := (leastWidth d).left
    rw [h] at l
    have z : 2 ≤ targetRows d := Nat.mul_le_mul_left 2 (targetPositive d)
    exact False.elim (Nat.not_succ_le_self 1 (Nat.le_trans z l))

theorem costFits {n d : Nat} {q : Chance} (h : addressBits d (sideLength q) ≤ n) :
    scaleCost q ≤ n := by
  have a := Nat.le_trans (widthPositive d) (Nat.le_add_right _ (addressWidth d))
  have b := Nat.mul_le_mul_right (square (sideLength q)) a
  rw [Nat.one_mul] at b
  exact Nat.le_trans (sideLarge q)
    (Nat.le_trans b (Nat.le_trans (Nat.le_add_right _ 1) h))

theorem costIdentity (q : Chance) (n m : Nat) :
    required q n m = scaleCost q * (n * triples (scaleFor n m)) := by
  rw [required,limitFor,scaleCost,Nat.mul_comm n,Rank.reassoc (roundsFactor q + roundsFactor q),
    Rank.reassoc (16*1260),Rank.reassoc 16]
#print axioms sideLarge
#print axioms widthPositive
#print axioms costFits
#print axioms costIdentity
end SatReview.Gen.Hist.Walsh
