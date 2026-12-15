import Pace
namespace SatReview.Gen.Hist
open Names
variable {A k x y z b : Nat}

inductive Descent (A : Nat) : Nat → Nat → Nat → Prop where
  | nil (x : Nat) : Descent A 0 x x
  | more {k x y z : Nat} : x + A*y ≤ A*x → 2 ≤ y →
      Descent A k y z → Descent A (k+1) x z

theorem dropLe (a : 0 < A) (h : x+A*y ≤ A*x) : y ≤ x :=
  Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_left _ x) h) a

theorem sumDrop (a : 0 < A) (h : Descent A k x z) :
    z ≤ x ∧ k*z + A*z ≤ A*x := by
  induction h with
  | nil x =>
    rw [Nat.zero_mul,Nat.zero_add]
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | @more k x y z step _ _ ih =>
    have le := Nat.le_trans ih.left (dropLe a step)
    refine ⟨le,?_⟩
    rw [Rank.addProduct,Nat.one_mul,Nat.add_comm (k*z),Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add le ih.right) step

theorem halfBlock (a : 0 < A) (h : Descent A A x z) : z+z ≤ x := by
  have p := (sumDrop a h).right
  rw [← Nat.mul_add] at p
  exact Nat.le_of_mul_le_mul_left p a

theorem splitDescent (a b : Nat) (h : Descent A (a+b) x z) :
    ∃ y, Descent A a x y ∧ Descent A b y z := by
  induction a generalizing x with
  | zero =>
    rw [Nat.zero_add] at h
    exact ⟨x,Descent.nil _,h⟩
  | succ a ih =>
    rw [Nat.succ_add] at h
    cases h with
    | more h l rest =>
      cases ih rest with
      | intro y hy => exact ⟨y,Descent.more h l hy.left,hy.right⟩

theorem blocksLeft (a : 0 < A) (n : Nat) (h : Descent A (n*A) x z) :
    2^n*z ≤ x := by
  induction n generalizing x with
  | zero =>
    rw [Nat.zero_mul] at h
    rw [Nat.pow_zero,Nat.one_mul]
    exact (sumDrop a h).left
  | succ n ih =>
    rw [Nat.succ_mul,Nat.add_comm] at h
    cases splitDescent A (n*A) h with
    | intro y hy =>
      have p := ih hy.right
      rw [Nat.pow_succ,Nat.mul_comm (2^n),Rank.reassoc,Nat.succ_mul 1,Nat.one_mul]
      exact Nat.le_trans (Nat.add_le_add p p) (halfBlock a hy.left)

theorem lowerTwo (h : Descent A k x z) (hx : 2 ≤ x) : 2 ≤ z := by
  induction h with
  | nil => exact hx
  | more _ l _ ih => exact ih l

theorem callCap (a : 0 < A) (n : Nat) (h : Descent A k (2^n) z)
    (hx : 2 ≤ 2^n) : k < n*A := by
  cases Nat.lt_or_ge k (n*A) with
  | inl lt => exact lt
  | inr ge =>
    cases Nat.le.dest ge with
    | intro v hv =>
      rw [← hv] at h
      cases splitDescent (n*A) v h with
      | intro y hy =>
        have u := blocksLeft a n hy.left
        have l := Nat.mul_lt_mul_of_pos_left (show 1 < y from lowerTwo hy.left hx) (powPos n)
        rw [Nat.mul_one] at l
        exact False.elim (Nat.not_le_of_gt l u)

#print axioms dropLe
#print axioms sumDrop
#print axioms halfBlock
#print axioms splitDescent
#print axioms blocksLeft
#print axioms lowerTwo
#print axioms callCap
end SatReview.Gen.Hist
