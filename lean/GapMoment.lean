import PairAverageZ
namespace SatReview.Gen.Hist.Walsh
open Names
variable {n : Nat}
theorem copyStats (p : 0 < n) (f : Nat → Z) (F : Z → Nat)
    (e : ∀ x, F (-x) = F x) :
    sumFirst (fun t => F (leftCopy n f t)) (n*n) = n*sumFirst (fun t => F (f t)) n ∧
    sumFirst (fun t => F (rightCopy n f t)) (n*n) = n*sumFirst (fun t => F (f t)) n := by
  constructor
  · refine (quotientSum (fun x _ => F (f x)) n n p).trans ?_
    exact (sumCongr _ _ n (fun x _ => addConst (F (f x)) n)).trans (scaleSum _ _ _)
  · refine (quotientSum (fun _ y => F (-f y)) n n p).trans ?_
    rw [addConst,sumCongr _ _ n (fun t _ => e (f t))]

theorem crossCopies (p : 0 < n) (f : Nat → Z) :
    jointEnergy (n*n) (leftCopy n f) (rightCopy n f) = square (second n f) := by
  refine (quotientSum (fun x y => energyZ (f x)*energyZ (-f y)) n n p).trans ?_
  rw [sumProduct n n (fun i => energyZ (f i)) (fun i => energyZ (-f i)),
    sumCongr _ _ n (fun i _ => energyNeg (f i))]
  rfl

theorem gapIdentities (p : 0 < n) (f : Nat → Z) (e : total f n = num 0) :
    second (n*n) (gap n f) = 2*(n*second n f) ∧
    fourth (n*n) (gap n f) = 2*(n*fourth n f)+6*square (second n f) := by
  have a := copyStats p f energyZ energyNeg
  have b := copyStats p f fourthZ (by intro x; rw [fourthZ,energyNeg]; rfl)
  rw [pairSecond p f e,pairFourth p f e,crossCopies p]
  unfold second fourth
  rw [a.left,a.right,b.left,b.right,twiceN,twiceN (n*sumFirst (fun t => fourthZ (f t)) n)]
  exact ⟨rfl,rfl⟩

theorem gapEstimate (p : 0 < n) {d : Nat} {X : SignTable} (h : fourWise n d X)
    (w : Nat → Z) :
    let f := gap n (form X w d)
    second (n*n) f = 2*((n*n)*second d w) ∧
    fourth (n*n) f ≤ 12*((n*n)*square (second d w)) := by
  have a := linearMoments h w (Nat.le_refl d)
  have b := gapIdentities p _ a.left
  intro f
  constructor
  · rw [b.left,a.right.left,Rank.reassoc]
  · rw [b.right,a.right.left,sqScale]
    have t := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left n a.right.right)
    apply Nat.le_trans (Nat.add_le_add_right t _)
    rw [← Rank.reassoc n n,rotateProduct (n*n) 3,← Rank.reassoc 2 3]
    unfold square
    rw [← Rank.addProduct]
    exact Nat.le_refl _
#print axioms copyStats
#print axioms crossCopies
#print axioms gapIdentities
#print axioms gapEstimate
end SatReview.Gen.Hist.Walsh
