import SignedOps
namespace SatReview.Gen.Hist.Walsh
open Names
theorem aa (x y z : Z) : (x+y)+z = x+(y+z) := by
  rw [← canon x,← canon y,← canon z,addDiff,addDiff,addDiff,addDiff,Nat.add_assoc,Nat.add_assoc x.neg]

theorem ma (x y z : Z) : (x*y)*z = x*(y*z) := by
  have e (a b c d e f : Nat) :
      (a*c+b*d)*e+(a*d+b*c)*f = a*(c*e+d*f)+b*(c*f+d*e) := by
    rw [Rank.addProduct,Rank.addProduct,Nat.mul_add,Nat.mul_add b,swapPair,
      Rank.reassoc,Rank.reassoc a d,Rank.reassoc b d,Rank.reassoc b c,Nat.add_comm (b*(d*e))]
  rw [← canon x,← canon y,← canon z,mulDiff,mulDiff,mulDiff,mulDiff,e,e _ _ _ _ z.neg z.pos]

theorem dist (x y z : Z) : x*(y+z) = x*y+x*z := by
  rw [← canon x,← canon y,← canon z,addDiff,mulDiff,mulDiff,mulDiff,addDiff,
    Nat.mul_add,Nat.mul_add x.neg,Nat.mul_add x.pos _ z.neg,Nat.mul_add x.neg _ z.pos,
    swapPair,swapPair (x.pos*y.neg)]

theorem distR (x y z : Z) : (x+y)*z = x*z+y*z := by rw [mc,dist,mc z x,mc z y]

theorem az (x : Z) : x+num 0 = x := canon x
theorem za (x : Z) : num 0+x = x := (ac _ _).trans (az x)
theorem mz (x : Z) : x*num 0 = num 0 := by
  rw [← canon x,← diffNum,mulDiff,Nat.mul_zero,Nat.mul_zero]
theorem zm (x : Z) : num 0*x = num 0 := (mc _ _).trans (mz x)
theorem mo (x : Z) : x*num 1 = x := by
  have h : x*num 1 = diff (x.pos*1+x.neg*0) (x.pos*0+x.neg*1) := rfl
  rw [h,Nat.mul_one,Nat.mul_one,Nat.mul_zero,Nat.mul_zero,Nat.zero_add,Nat.add_zero,canon]
theorem om (x : Z) : num 1*x = x := (mc _ _).trans (mo x)

theorem na (x : Z) : x + -x = num 0 := by
  rw [← canon x,diffNeg,addDiff,Nat.add_comm x.pos]
  have h := diagDiff 0 0 (x.neg+x.pos)
  rw [Nat.zero_add] at h
  exact h

theorem nn (x : Z) : -(-x) = x := by rw [← canon x,diffNeg,diffNeg]
theorem nm (x y : Z) : (-x)*y = -(x*y) := by
  rw [← canon x,← canon y,diffNeg,mulDiff,mulDiff,diffNeg,Nat.add_comm (x.neg*y.pos),
    Nat.add_comm (x.neg*y.neg)]
theorem mn (x y : Z) : x*(-y) = -(x*y) := by rw [mc,nm,mc y x]
theorem nd (x y : Z) : -(x+y) = -x + -y := by
  rw [← canon x,← canon y,addDiff,diffNeg,diffNeg,diffNeg,addDiff]

theorem difference (a b : Nat) : num a + -num b = diff a b := by
  rw [← diffNum,← diffNum,diffNeg,addDiff,Nat.zero_add,Nat.add_zero]
#print axioms aa
#print axioms ma
#print axioms dist
#print axioms distR
#print axioms az
#print axioms za
#print axioms mz
#print axioms zm
#print axioms mo
#print axioms om
#print axioms na
#print axioms nn
#print axioms nm
#print axioms mn
#print axioms nd
#print axioms difference
end SatReview.Gen.Hist.Walsh
