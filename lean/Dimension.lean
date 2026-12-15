import AddressSlack
namespace SatReview.Gen.Hist.Walsh
open Names
def dimension (n m : Nat) := scaleFor n m ^ 8

theorem scaleBound (n m : Nat) : n ≤ scaleFor n m :=
  Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ m)

theorem scalePositive (n m : Nat) : 0 < scaleFor n m :=
  Nat.lt_of_lt_of_le (Nat.zero_lt_succ (n+1)) (Nat.le_add_right _ m)

theorem dimensionPositive (n m : Nat) : 0 < dimension n m :=
  powerPositive (scalePositive _ _) _

theorem fifth (s : Nat) : s * (s * triples s) = s^5 := by
  have h (j : Nat) : s^(j+1) = s*s^j := by rw [Nat.pow_succ,Nat.mul_comm]
  rw [h 4,h 3,h 2,h 1,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  rfl

theorem fitsDimension {q : Chance} {n m d : Nat}
    (fit : addressBits d (sideLength q) ≤ n) : required q n m ≤ dimension n m := by
  have v := scaleBound n m
  have c := Nat.le_trans (costFits fit) v
  have u := Nat.mul_le_mul c (Nat.mul_le_mul_right (triples (scaleFor n m)) v)
  rw [fifth] at u
  rw [costIdentity]
  exact Nat.le_trans u (Nat.pow_le_pow_of_le_right (scalePositive _ _) (by decide : 5 ≤ 8))

theorem automaticError {q : Chance} {e : Nat} {g : CNF (e+1)}
    (fit : addressBits (dimension (e+1) g.length) (sideLength q) ≤ e+1) :
    errorFits q g (dimension (e+1) g.length) (sideLength q) :=
  scheduleFits (fitsDimension fit) fit
#print axioms scaleBound
#print axioms scalePositive
#print axioms dimensionPositive
#print axioms fifth
#print axioms fitsDimension
#print axioms automaticError
end SatReview.Gen.Hist.Walsh
