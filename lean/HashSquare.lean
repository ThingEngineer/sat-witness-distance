import HashJoint
namespace SatReview.Gen.Hist.Iso
open Names
theorem doubleCount (n j : Nat) (f : Nat → Nat) (b : Bits) :
    square (kept n j f b) =
      sumFirst (fun x => sumFirst (fun y => joint n j f x y b) (2^n)) (2^n) := by
  unfold square kept joint
  rw [← sumRight]
  apply sumCongr
  intro x _
  rw [scaleSum]

theorem keptSquare {n : Nat} {f : Nat → Nat} (a : bounded n f) (j : Nat) :
    square (2^j) * coinTotal (hashBits n j) (fun b => square (kept n j f b)) ≤
      sumFirst f (2^n) * (2^j + sumFirst f (2^n)) * tapes (hashBits n j) := by
  let t := hashBits n j
  let N := 2^n
  let r := fun x b => sumFirst (fun y => joint n j f x y b) N
  rw [coinEq _ _ _ (fun b _ => doubleCount n j f b),coinSum _ _ r,← scaleSum]
  have l (x : Nat) (p : x < N) : square (2^j) * coinTotal t (r x) ≤
      f x * (2^j + sumFirst f N)*tapes t := by
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_eq (coinSum t N (joint n j f x)))) (rowBound a j p)
  apply Nat.le_trans (termwise _ _ _ l)
  rw [sumRight,sumRight]
  exact Nat.le_refl _

def isolated (n j : Nat) (f : Nat → Nat) (b : Bits) := kept n j f b == 1

theorem singletonPoint (v : Nat) : 2*v ≤ bit (v == 1) + square v := by
  cases v with
  | zero => decide
  | succ v =>
    cases v with
    | zero => decide
    | succ v =>
      have u : 2 ≤ v+2 := Nat.le_add_left _ _
      exact Nat.le_trans (Nat.mul_le_mul_right _ u) (Nat.le_add_left _ _)

theorem singletonAverage (n j : Nat) (f : Nat → Nat) :
    2*coinTotal (hashBits n j) (kept n j f) ≤
      coinTotal (hashBits n j) (fun b => bit (isolated n j f b)) +
      coinTotal (hashBits n j) (fun b => square (kept n j f b)) := by
  rw [← coinScale,← coinAdd]
  exact coinMono _ _ _ (fun b _ => singletonPoint _)
#print axioms doubleCount
#print axioms keptSquare
#print axioms singletonPoint
#print axioms singletonAverage
end SatReview.Gen.Hist.Iso
