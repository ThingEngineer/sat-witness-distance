import Reduction
namespace SatReview.Gen.Hist
open Names
def gather (keep : Nat → Bool) : Nat → Nat → List Nat
  | _,0 => []
  | s,k+1 => if keep s then s :: gather keep (s+1) k else gather keep (s+1) k

structure Increasing (s endAt : Nat) (xs : List Nat) : Prop where
  bound : ∀ i, i < xs.length → s ≤ xs.getD i 0 ∧ xs.getD i 0 < endAt
  order : ∀ i j, i < j → j < xs.length → xs.getD i 0 < xs.getD j 0

theorem gatherShape (keep : Nat → Bool) (s k : Nat) :
    (gather keep s k).length ≤ k ∧ Increasing s (s+k) (gather keep s k) := by
  induction k generalizing s with
  | zero =>
    refine ⟨Nat.le_refl _,fun i hi => False.elim (Nat.not_lt_zero _ hi),?_⟩
    exact fun i j _ hj => False.elim (Nat.not_lt_zero _ hj)
  | succ k ih =>
    have h := ih (s+1)
    rw [Nat.succ_add] at h
    rw [gather]
    cases decEq (keep s) true with
    | isFalse no =>
      rw [if_neg no]
      refine ⟨Nat.le_trans h.left (Nat.le_succ _),?_,h.right.order⟩
      intro i hi
      exact ⟨Nat.le_trans (Nat.le_succ s) (h.right.bound i hi).left,(h.right.bound i hi).right⟩
    | isTrue yes =>
      rw [if_pos yes]
      refine ⟨Nat.succ_le_succ h.left,?_,?_⟩
      · intro i hi
        cases i with
        | zero => exact ⟨Nat.le_refl _,Nat.succ_le_succ (Nat.le_add_right _ _)⟩
        | succ i =>
          have b := h.right.bound i (Nat.lt_of_succ_lt_succ hi)
          exact ⟨Nat.le_trans (Nat.le_succ s) b.left,b.right⟩
      · intro i j lt hj
        cases j with
        | zero => exact False.elim (Nat.not_lt_zero _ lt)
        | succ j =>
          have q := Nat.lt_of_succ_lt_succ hj
          cases i with
          | zero => exact (h.right.bound j q).left
          | succ i => exact h.right.order i j (Nat.lt_of_succ_lt_succ lt) q

theorem gatherKeeps (keep : Nat → Bool) (s k t : Nat) (lo : s ≤ t) (hi : t < s+k)
    (ok : keep t = true) : ∃ j, j < (gather keep s k).length ∧ (gather keep s k).getD j 0 = t := by
  induction k generalizing s with
  | zero => exact False.elim (Nat.not_le_of_gt hi lo)
  | succ k ih =>
    rw [gather]
    cases Nat.lt_or_ge s t with
    | inr ge =>
      have e := Nat.le_antisymm lo ge
      rw [e,if_pos ok]
      exact ⟨0,Nat.zero_lt_succ _,rfl⟩
    | inl lt =>
      have b : t < (s+1)+k := by rw [Nat.succ_add]; exact hi
      cases ih (s+1) lt b with
      | intro j hj =>
        cases decEq (keep s) true with
        | isTrue yes =>
          rw [if_pos yes]
          exact ⟨j+1,Nat.succ_lt_succ hj.left,hj.right⟩
        | isFalse no => rw [if_neg no]; exact ⟨j,hj⟩

#print axioms gatherShape
#print axioms gatherKeeps
end SatReview.Gen.Hist
