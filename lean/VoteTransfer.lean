import GridReindex
namespace SatReview.Gen.Hist.Walsh
open Names
def pairedMatrix (x y : Axis) (w : VoteMatrix) :=
  pairedValue (tensorEntry x) (tensorEntry y) (weight w) (tensorWidth x) (tensorWidth y)

def twoGaps (x y : Axis) (w : VoteMatrix) :=
  bilinearGap (tensorEntry x) (tensorEntry y) (2^bitsUsed x) (2^bitsUsed y)
    (tensorWidth x) (tensorWidth y) (weight w)

theorem changeVariables (x y : Axis) (w : VoteMatrix) (H : Z → Nat) :
    let n := 2^bitsUsed x
    let m := 2^bitsUsed y
    sumFirst (fun u => sumFirst (fun v => H (twoGaps x y w u v)) (n*n)) (m*m) =
      sumFirst (fun u => sumFirst (fun v => H (pairedMatrix x y w
        (u/m) (u%m) (v/n) (v%n))) (n*n)) (m*m) := by
  intro n m
  apply sumCongr
  intro u _
  apply sumCongr
  intro v _
  exact congrArg H (pairedAt _ _ _ _ _ _ _ _ _)

theorem transferSecond (x y : Axis) (w : VoteMatrix) :
    let n := 2^bitsUsed x
    let m := 2^bitsUsed y
    let P := periodXY x y
    sumFirst (fun u => second (n*n) (twoGaps x y w u)) (m*m) =
      4*sqTotal (matrixCount x y w) (rectangle P n) (P*P) := by
  intro n m P
  exact (changeVariables x y w energyZ).trans (transferGrid (m:=m) (n:=n)
    (powPos _) (powPos _) (fun r s a b => energyZ (pairedMatrix x y w r s a b))
    (fun b => square (mixed (matrixCount x y w) b)) (pairedEnergy x y w))

theorem transferFourth (x y : Axis) (w : VoteMatrix) :
    let n := 2^bitsUsed x
    let m := 2^bitsUsed y
    let P := periodXY x y
    sumFirst (fun u => fourth (n*n) (twoGaps x y w u)) (m*m) =
      16*totalFourth (matrixCount x y w) (rectangle P n) (P*P) := by
  intro n m P
  refine (changeVariables x y w fourthZ).trans (transferGrid (m:=m) (n:=n)
    (powPos _) (powPos _) (fun r s a b => fourthZ (pairedMatrix x y w r s a b))
    (fun b => square (square (mixed (matrixCount x y w) b))) ?_)
  intro r s a b l k
  dsimp only
  rw [fourthZ,pairedMatrix,pairedEnergy x y w r s a b l k,sqScale]
  rfl
#print axioms changeVariables
#print axioms transferSecond
#print axioms transferFourth
end SatReview.Gen.Hist.Walsh
