import TriangleNat
namespace SatReview.Gen.Hist
open Names
structure Band (C n W : Nat) (f : Nat → Nat) : Prop where
  lower : square n * W ≤ square (C*sumFirst f n)
  upper : normN n f ≤ square C * (n*W)

variable {m n d A B : Nat} {w : Nat → Nat} {z f : Nat → Nat → Nat}

theorem productLower
    (p : ∀ i, i < d → Band B m (w i) (fun j => z j i))
    (q : ∀ j, j < m → Band A n (normN d (z j)) (f j)) :
    square (m*n) * sumFirst w d ≤ square (A*B*sumFirst (fun j => sumFirst (f j) n) m) := by
  let v := fun i => sumFirst (fun j => z j i) m
  have h : square m * sumFirst w d ≤ square B * normN d v := by
    unfold normN
    rw [← scaleSum,← scaleSum]
    apply firstMono
    intro i hi
    exact Nat.le_trans (p i hi).lower (Nat.le_of_eq (sqScale _ _))
  have u := triangleSum n d m z (fun j => A*sumFirst (f j) n)
    (fun j l => (q j l).lower)
  rw [scaleSum] at u
  have g := Nat.mul_le_mul_left (square n) h
  rw [rotateProduct _ (square B)] at g
  have r := Nat.le_trans g (Nat.mul_le_mul_left (square B) u)
  rw [← Rank.reassoc,← sqScale,Nat.mul_comm n m,← sqScale,← Rank.reassoc B,
    Nat.mul_comm B A] at r
  exact r

theorem productUpper
    (p : ∀ i, i < d → Band B m (w i) (fun j => z j i))
    (q : ∀ j, j < m → Band A n (normN d (z j)) (f j)) :
    sumFirst (fun j => normN n (f j)) m ≤ square (A*B) * (m*n*sumFirst w d) := by
  have h : sumFirst (fun j => normN d (z j)) m ≤ square B * (m*sumFirst w d) := by
    unfold normN
    rw [transpose (fun j i => square (z j i)),← scaleSum,← scaleSum]
    exact firstMono _ _ _ (fun i hi => (p i hi).upper)
  have l := firstMono (fun j => normN n (f j))
    (fun j => square A * (n*normN d (z j))) m (fun j hj => (q j hj).upper)
  rw [scaleSum,scaleSum] at l
  have e := Nat.le_trans l (Nat.mul_le_mul_left (square A) (Nat.mul_le_mul_left n h))
  rw [rotateProduct n (square B),rotateProduct n m,← Rank.reassoc m n,
    ← Rank.reassoc,← sqScale] at e
  exact e

#print axioms productLower
#print axioms productUpper
end SatReview.Gen.Hist
