import VoteCenter
namespace SatReview.Gen.Hist.Walsh
open Names
def colChange (X : SignTable) (i a b : Nat) := col X i a + -col X i b

theorem formChange (X : SignTable) (w : Nat → Z) (d a b : Nat) :
    form X w d a + -form X w d b = total (fun i => w i * colChange X i a b) d := by
  rw [form,form,← totalNeg,← totalAdd]
  apply totalCong
  intro i _
  rw [colChange,dist,mn]

def pairedValue (X Y : SignTable) (w : Nat → Nat → Z) (d e r s a b : Nat) :=
  total (fun i => total (fun j => (w i j * colChange Y j r s) * colChange X i a b) e) d

theorem pairedAt (X Y : SignTable) (w : Nat → Nat → Z) (n m d e u v : Nat) :
    bilinearGap X Y n m d e w u v =
      pairedValue X Y w d e (u/m) (u%m) (v/n) (v%n) := by
  unfold bilinearGap gap leftCopy rightCopy
  rw [formChange]
  apply totalCong
  intro i _
  rw [rowGap,gap,leftCopy,rightCopy,formChange,← totalRight]

def scaledCross (a b c d : Nat) := num 2*diff (a+b) (c+d)

theorem totalCross (a b c d : Nat → Nat) (n : Nat) :
    total (fun i => scaledCross (a i) (b i) (c i) (d i)) n =
      scaledCross (sumFirst a n) (sumFirst b n) (sumFirst c n) (sumFirst d n) := by
  unfold scaledCross
  rw [totalMul,← addSums,← addSums]
  have f (u v : Nat → Nat) : total (fun i => diff (u i) (v i)) n =
      diff (sumFirst u n) (sumFirst v n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [total,ih,addDiff,sumFirst,sumFirst]
  rw [f]

def countAt (x y : Axis) (w : VoteMatrix) (r a : Nat) :=
  matrixTotal x y (fun i j => oppositeCount (w i j) (tensorEntry x i a) (tensorEntry y j r))

theorem gridExpansion (x y : Axis) (w : VoteMatrix) (r s a b : Nat) :
    pairedValue (tensorEntry x) (tensorEntry y) (weight w)
      (tensorWidth x) (tensorWidth y) r s a b =
    scaledCross (countAt x y w r a) (countAt x y w s b)
      (countAt x y w r b) (countAt x y w s a) := by
  unfold countAt matrixTotal
  rw [← totalCross]
  apply totalCong
  intro i _
  rw [← totalCross]
  apply totalCong
  intro j _
  exact gateDifference _ _ _ _ _
#print axioms formChange
#print axioms pairedAt
#print axioms totalCross
#print axioms gridExpansion
end SatReview.Gen.Hist.Walsh
