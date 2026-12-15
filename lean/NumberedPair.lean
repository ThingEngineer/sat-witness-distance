import ClausesExact
namespace SatReview.Gen.Hist.VM.Numbered
open Names Iso SatReview.Gen.Hist.VM.Tableau SatReview.Gen.Hist.VM.Clauses
def pair (i j : Nat) := (i+j)*(i+j)+i
def root (z : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if (k+1)*(k+1) ≤ z then k+1 else root z k
def unpack (z : Nat) :=
  let s := root z z
  let i := z-s*s
  (i,s-i)

theorem interval (i j : Nat) :
    let s := i+j
    s ≤ pair i j ∧ s*s ≤ pair i j ∧ pair i j < (s+1)*(s+1) := by
  let s := i+j
  have l : s ≤ s*s := by
    cases s with
    | zero => exact Nat.zero_le _
    | succ k =>
      rw [Nat.mul_succ]
      exact Nat.le_add_left _ _
  have a : s*s ≤ pair i j := Nat.le_add_right _ _
  refine ⟨Nat.le_trans l a,a,?_⟩
  dsimp only
  rw [Nat.mul_succ, Nat.succ_mul]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right i j) _)
    (Nat.succ_le_succ (Nat.le_add_right _ _))

theorem locate {z s : Nat} (a : s*s ≤ z) (b : z < (s+1)*(s+1)) (k : Nat) (l : s ≤ k) :
    root z k = s := by
  induction k with
  | zero => exact (Nat.eq_zero_of_le_zero l).symm
  | succ k ih =>
    rw [root]
    cases Nat.lt_or_ge k s with
    | inl h =>
      have e : k+1 = s := Nat.le_antisymm h l
      rw [e,if_pos a]
    | inr h =>
      have u := Nat.lt_of_lt_of_le b (Nat.mul_le_mul (Nat.succ_le_succ h) (Nat.succ_le_succ h))
      rw [if_neg (Nat.not_le_of_gt u)]
      exact ih h

theorem inverse (i j : Nat) : unpack (pair i j) = (i,j) := by
  have a := interval i j
  unfold unpack
  dsimp only
  rw [locate a.right.left a.right.right _ a.left,pair,Rank.subtractPrefix,Rank.subtractPrefix]
#print axioms interval
#print axioms locate
#print axioms inverse
end SatReview.Gen.Hist.VM.Numbered
