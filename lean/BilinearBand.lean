import FrameAxis
namespace SatReview.Gen.Hist
open Names
variable {x y : Axis} {w : VoteMatrix}

def positiveMatrix (x y : Axis) (w : VoteMatrix) (t : Nat) :=
  matrixTotal x y (fun i j =>
    w i j (tensorEntry x i t == tensorEntry y j (t/2^bitsUsed x)))

theorem matrixCombine (p : validVotes x y w) (t : Nat) :
    positiveMatrix x y w t + matrixCount x y w t = matrixMass x y := by
  unfold positiveMatrix matrixCount matrixTotal matrixMass
  rw [← addSums,Rank.reassoc]
  have e : sumFirst (fun _ => tensorWidth y*13) (tensorWidth x) =
      tensorWidth x*(tensorWidth y*13) := addConst _ _
  rw [← e]
  apply sumCongr
  intro i hi
  dsimp only
  rw [← addSums]
  refine Eq.trans ?_ (addConst 13 (tensorWidth y))
  apply sumCongr
  intro j hj
  have a (b : Bool) : w i j b + w i j (!b) = 13 := by
    cases b with
    | true => exact p i j hi hj
    | false => exact (Nat.add_comm _ _).trans (p i j hi hj)
  exact a _

theorem contrast (a b k : Nat) (e : a+b = k) : delta (2*b) k = delta a b := by
  rw [twiceN,← e,deltaShift]
  cases deltaSplit a b with
  | inl h => exact (gapEq h).right
  | inr h => exact (gapEq h).left

theorem formNested (p : validVotes x y w) (j r : Nat) (l : r < 2^bitsUsed x) :
    amplitude (matrixMass x y) (matrixCount x y w) (j*2^bitsUsed x+r) =
    nestedProjection (tensorEntry x) (tensorEntry y) (tensorWidth x) (tensorWidth y) w j r := by
  let t := j*2^bitsUsed x+r
  have u : t/2^bitsUsed x = j :=
    (qrAt (i:=j) (x:=t) (powPos _) l (by rw [Nat.mul_comm])).left.symm
  have s : lowSame (bitsUsed x) t r := by
    have e : t = 2^bitsUsed x*j+r := by rw [Nat.mul_comm]
    rw [e]
    exact lowDigit _ _ _
  let a := fun i => projectSide (tensorEntry y) (tensorWidth y) (w i) j
  have ep : positiveMatrix x y w t = projectSide (tensorEntry x) (tensorWidth x) a r true := by
    apply sumCongr
    intro i _
    apply sumCongr
    intro k _
    dsimp only
    rw [u,tensorDigits x i t r s]
    cases tensorEntry x i r <;> rfl
  have en : matrixCount x y w t = projectSide (tensorEntry x) (tensorWidth x) a r false := by
    apply sumCongr
    intro i _
    apply sumCongr
    intro k _
    dsimp only [oppositeCount]
    rw [u,tensorDigits x i t r s]
    cases tensorEntry x i r <;> cases tensorEntry y k j <;> rfl
  have h := contrast _ _ _ (matrixCombine p t)
  rw [ep,en] at h
  exact (congrArg (fun n => delta (2*n) (matrixMass x y)) en).trans h

theorem twoFrames {A B : Nat} (p : frameBound A (2^bitsUsed x) (tensorWidth x) (tensorEntry x))
    (q : frameBound B (2^bitsUsed y) (tensorWidth y) (tensorEntry y))
    (h : validVotes x y w) :
    Band (A*B) (periodXY x y) (matrixNorm x y w)
      (amplitude (matrixMass x y) (matrixCount x y w)) :=
  nestedBand p q w _ (fun j r _ l => formNested h j r l)

theorem blocksToEstimates {C D : Nat} (a : blockFrames C x) (b : blockFrames C y)
    (scale : C^x.length*C^y.length ≤ D^2) : tensorEstimates D x y := by
  intro w h
  have u := twoFrames (axisFrame a) (axisFrame b) h
  exact ⟨Nat.le_trans u.lower (squareLe (Nat.mul_le_mul_right _ scale)),
    Nat.le_trans u.upper (Nat.mul_le_mul_right _ (squareLe scale))⟩

#print axioms matrixCombine
#print axioms contrast
#print axioms formNested
#print axioms twoFrames
#print axioms blocksToEstimates
end SatReview.Gen.Hist
