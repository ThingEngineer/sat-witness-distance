import VoteExpansion
namespace SatReview.Gen.Hist.Walsh
open Names
theorem countOnGrid (x y : Axis) (w : VoteMatrix) (r a : Nat) (l : a < 2^bitsUsed x) :
    matrixCount x y w (r*2^bitsUsed x+a) = countAt x y w r a := by
  have q := qrAt (i:=r) (x:=r*2^bitsUsed x+a) (powPos _) l (by rw [Nat.mul_comm])
  unfold matrixCount countAt
  rw [← q.left]
  apply sumCongr
  intro i _
  apply sumCongr
  intro j _
  have h : lowSame (bitsUsed x) (r*2^bitsUsed x+a) a := by
    intro k u
    rw [Nat.mul_comm,lowDigit _ _ _ _ u]
  dsimp only
  rw [tensorDigits x i _ _ h]

def corners (n r s a b : Nat) : Box :=
  ⟨r*n+a,r*n+b,s*n+a,s*n+b⟩

theorem pairedEnergy (x y : Axis) (w : VoteMatrix) (r s a b : Nat)
    (l : a < 2^bitsUsed x) (k : b < 2^bitsUsed x) :
    energyZ (pairedValue (tensorEntry x) (tensorEntry y) (weight w)
      (tensorWidth x) (tensorWidth y) r s a b) =
    4*square (mixed (matrixCount x y w) (corners (2^bitsUsed x) r s a b)) := by
  rw [gridExpansion,scaledCross,energyMul,energyZ,energyZ,magDiff]
  unfold mixed corners
  dsimp only
  rw [countOnGrid _ _ _ _ _ l,countOnGrid _ _ _ _ _ k,
    countOnGrid _ _ _ _ _ k,countOnGrid _ _ _ _ _ l]
  rfl

theorem cornerAt {n a b : Nat} (r s : Nat) (l : a < n) (k : b < n) :
    let i := r*n+a
    let j := s*n+b
    (⟨i,mix n i j,mix n j i,j⟩ : Box) = corners n r s a b := by
  have q := qrAt (i:=r) (x:=r*n+a) (Nat.lt_of_le_of_lt (Nat.zero_le _) l) l
    (by rw [Nat.mul_comm])
  have t := qrAt (i:=s) (x:=s*n+b) (Nat.lt_of_le_of_lt (Nat.zero_le _) k) k
    (by rw [Nat.mul_comm])
  dsimp only
  unfold mix
  rw [← q.left,← t.left,← q.right,← t.right]
  rfl
#print axioms countOnGrid
#print axioms pairedEnergy
#print axioms cornerAt
end SatReview.Gen.Hist.Walsh
