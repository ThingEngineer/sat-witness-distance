import VectorBound
namespace SatReview.Gen.Hist.Walsh
open Names
def bilinearGap (X Y : SignTable) (n m d e : Nat) (w : Nat → Nat → Z) (b a : Nat) :=
  gap n (form X (rowGap Y m e w b) d) a

theorem bilinearMoments {n m d e : Nat} {X Y : SignTable}
    (pn : 0 < n) (pm : 0 < m) (x : fourWise n d X) (y : fourWise m e Y)
    (w : Nat → Nat → Z) :
    let D := bilinearGap X Y n m d e w
    let W := massZ d e w
    sumFirst (fun b => second (n*n) (D b)) (m*m) = 4*((m*n)*(m*n)*W) ∧
    sumFirst (fun b => fourth (n*n) (D b)) (m*m) ≤ 144*((m*n)*(m*n)*square W) := by
  intro D W
  let S := fun b => second d (rowGap Y m e w b)
  have h := vectorMoments pm y d w
  have v := fun b => gapEstimate pn x (rowGap Y m e w b)
  have r (a b u : Nat) :
      a*((n*n)*(b*((m*m)*u))) = (a*b)*((m*n)*(m*n)*u) := by
    rw [rotateProduct (n*n) b,← Rank.reassoc a b,rotateProduct (n*n) (m*m),
      ← Rank.reassoc (m*m),mulPair m m n n]
  constructor
  · have l := sumCongr (fun b => second (n*n) (D b)) (fun b => 2*((n*n)*S b))
      (m*m) (fun b _ => (v b).left)
    have t : sumFirst S (m*m) = 2*((m*m)*W) := h.left
    rw [l,scaleSum,scaleSum,t]
    exact r 2 2 _
  · have l := firstMono (fun b => fourth (n*n) (D b)) (fun b => 12*((n*n)*square (S b)))
      (m*m) (fun b _ => (v b).right)
    rw [scaleSum,scaleSum] at l
    exact Nat.le_trans l (Nat.le_trans (Nat.mul_le_mul_left 12
      (Nat.mul_le_mul_left (n*n) h.right)) (Nat.le_of_eq (r 12 12 _)))
#print axioms bilinearMoments
end SatReview.Gen.Hist.Walsh
