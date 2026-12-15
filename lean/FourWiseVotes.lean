import VoteTransfer
namespace SatReview.Gen.Hist.Walsh
open Names
def independentAxis (x : Axis) :=
  fourWise (2^bitsUsed x) (tensorWidth x) (tensorEntry x)

def independentBlock (b : Block) :=
  fourWise (2^b.width) (blockWidth b) (blockEntry b)

variable {x y : Axis}

theorem momentsForAllVotes (a : independentAxis x) (b : independentAxis y) (w : VoteMatrix) :
    let P := periodXY x y
    let boxes := rectangle P (2^bitsUsed x)
    sqTotal (matrixCount x y w) boxes (P*P) = P*P*matrixNorm x y w ∧
    totalFourth (matrixCount x y w) boxes (P*P) ≤ P*P*(9*square (matrixNorm x y w)) := by
  have q := bilinearMoments (powPos _) (powPos _) a b (weight w)
  have z := q.left
  have v := q.right
  intro P boxes
  constructor
  · have u := (transferSecond x y w).symm.trans z
    rw [weightMass] at u
    exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq u) (by decide))
      (Nat.le_of_mul_le_mul_left (Nat.le_of_eq u.symm) (by decide))
  · have u := Nat.le_trans (Nat.le_of_eq (transferFourth x y w).symm) v
    rw [weightMass] at u
    refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 16)
    rw [rotateProduct (P*P) 9,← Rank.reassoc 16 9]
    exact u

theorem fourWiseVotes (a : independentAxis x) (b : independentAxis y) :
    voteMoments x y := fun w _ => momentsForAllVotes a b w

theorem singleAxis {b : Block} (h : independentBlock b) : independentAxis [b] := by
  unfold independentAxis
  have t : tensorWidth [b] = blockWidth b := Nat.mul_one _
  have w : bitsUsed [b] = b.width := (usedCons _ _).trans (Nat.add_zero _)
  rw [t,w]
  have e (ps : Pattern) : freqAt (tensorEntry [b]) (2^b.width) ps =
      freqAt (blockEntry b) (2^b.width) ps := by
    apply sumCongr
    intro r _
    induction ps with
    | nil => rfl
    | cons ib ps ih =>
      cases ib with
      | mk i v => rw [mask,mask,oneEntry,ih]
  intro i l ps r s
  rw [e,e]
  exact h i l ps r s
#print axioms momentsForAllVotes
#print axioms fourWiseVotes
#print axioms singleAxis
end SatReview.Gen.Hist.Walsh
