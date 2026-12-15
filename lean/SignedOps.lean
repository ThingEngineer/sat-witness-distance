import SignedPair
namespace SatReview.Gen.Hist.Walsh
open Names
theorem surplus (a b : Nat) : ∃ t, (diff a b).pos+t = a ∧ (diff a b).neg+t = b := by
  induction a generalizing b with
  | zero => rw [diffZero]; exact ⟨0,rfl,rfl⟩
  | succ a ih =>
    cases b with
    | zero => exact ⟨0,rfl,rfl⟩
    | succ b =>
      cases ih b with
      | intro t h => exact ⟨t+1,congrArg Nat.succ h.left,congrArg Nat.succ h.right⟩

theorem addDiff (a b c d : Nat) :
    diff a b + diff c d = diff (a+c) (b+d) := by
  cases surplus a b with
  | intro t g =>
    cases surplus c d with
    | intro u h =>
      have f (x y : Z) : x+y = diff (x.pos+y.pos) (x.neg+y.neg) := rfl
      rw [f]
      exact (diagDiff _ _ (t+u)).symm.trans (by rw [swapPair,g.left,h.left,swapPair,g.right,h.right])

theorem mulExtra (a b c d t : Nat) :
    diff ((a+t)*c+(b+t)*d) ((a+t)*d+(b+t)*c) = diff (a*c+b*d) (a*d+b*c) := by
  rw [Rank.addProduct,Rank.addProduct,Rank.addProduct,Rank.addProduct,
    swapPair,swapPair (a*d),Nat.add_comm (t*d) (t*c),diagDiff]

theorem mulDiff (a b c d : Nat) :
    diff a b * diff c d = diff (a*c+b*d) (a*d+b*c) := by
  have left (x y : Z) : x*y = diff (x.pos*y.pos+x.neg*y.neg) (x.pos*y.neg+x.neg*y.pos) := rfl
  have eq (a b c d : Nat) : diff (a*c+b*d) (a*d+b*c) = diff (c*a+d*b) (c*b+d*a) := by
    rw [Nat.mul_comm a c,Nat.mul_comm b d,Nat.mul_comm a d,Nat.mul_comm b c,Nat.add_comm (d*a)]
  cases surplus a b with
  | intro t g =>
    cases surplus c d with
    | intro u h =>
      rw [left]
      refine (mulExtra _ _ _ _ t).symm.trans ?_
      rw [g.left,g.right,eq]
      refine (mulExtra _ _ _ _ u).symm.trans ?_
      rw [h.left,h.right,eq]

theorem numAdd (a b : Nat) : num a + num b = num (a+b) := diffNum _
theorem numMul (a b : Nat) : num a * num b = num (a*b) := by
  rw [← diffNum,← diffNum,mulDiff,Nat.zero_mul,Nat.mul_zero,Nat.zero_mul,diffNum,Nat.add_zero]

theorem ac (x y : Z) : x+y = y+x := by
  have f (x y : Z) : x+y = diff (x.pos+y.pos) (x.neg+y.neg) := rfl
  rw [f,f y x,Nat.add_comm x.pos,Nat.add_comm x.neg]

theorem mc (x y : Z) : x*y = y*x := by
  have f (x y : Z) : x*y = diff (x.pos*y.pos+x.neg*y.neg) (x.pos*y.neg+x.neg*y.pos) := rfl
  rw [f,f y x,Nat.mul_comm x.pos,Nat.mul_comm x.neg,Nat.mul_comm x.pos y.neg,
    Nat.mul_comm x.neg y.pos,Nat.add_comm (y.neg*x.pos)]
#print axioms surplus
#print axioms addDiff
#print axioms mulExtra
#print axioms mulDiff
#print axioms numAdd
#print axioms numMul
#print axioms ac
#print axioms mc
end SatReview.Gen.Hist.Walsh
