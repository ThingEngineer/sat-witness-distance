import BuildFrame
namespace SatReview.Gen.Hist
open Names
theorem quadStep {s : Nat} (h : 20 ≤ s) :
    (s+1)*(s+1)+13 ≤ 2*(s*s+13) := by
  have p := Nat.mul_le_mul_right s (Nat.le_trans (show 2 ≤ 20 from by decide) h)
  rw [twiceN] at p
  have e : (s+1)*(s+1) = s*s+(s+s)+1 := by
    rw [Nat.succ_mul,Nat.mul_succ,← Nat.add_assoc (s*s+s),Nat.add_assoc (s*s) s s]
  rw [e,twiceN,swapPair,Nat.add_assoc (s*s+(s+s))]
  exact Nat.add_le_add (Nat.add_le_add_left p _) (show 1+13 ≤ 13+13 from by decide)

theorem rowRoom (s : Nat) (h : 20 ≤ s) : 1024*(s*s+13) ≤ 2^s := by
  cases Nat.le.dest h with
  | intro j e =>
    rw [← e]
    clear e h
    induction j with
    | zero => decide
    | succ j ih =>
      rw [Nat.add_succ 20 j,Nat.pow_succ,Nat.mul_comm _ 2]
      have a := Nat.mul_le_mul_left 1024 (quadStep (Nat.le_add_right 20 j))
      rw [rotateProduct 1024 2] at a
      exact Nat.le_trans a (Nat.mul_le_mul_left 2 ih)

theorem leastCover (m t : Nat) (h : m ≤ 2^t) :
    ∃ j, j ≤ t ∧ m ≤ 2^j ∧ ∀ i, i < j → 2^i < m := by
  induction t with
  | zero => exact ⟨0,Nat.le_refl _,h,fun i l => False.elim (Nat.not_lt_zero _ l)⟩
  | succ t ih =>
    cases Nat.lt_or_ge (2^t) m with
    | inl l => exact ⟨t+1,Nat.le_refl _,h,fun i g =>
        Nat.lt_of_le_of_lt (powMono (Nat.le_of_lt_succ g)) l⟩
    | inr g => cases ih g with
      | intro j v => exact ⟨j,Nat.le_trans v.left (Nat.le_succ t),v.right⟩

theorem rowBudget {s L : Nat} (h : 20 ≤ s) (l : L ≤ s) :
    512*2^(s*L)*(s*L+13) ≤ 2^(s*L+(s-1)) := by
  have v := Nat.le_trans (Nat.mul_le_mul_left 1024 (Nat.add_le_add_right
    (Nat.mul_le_mul_left s l) 13)) (rowRoom s h)
  have g : 1 ≤ s := Nat.le_trans (by decide) h
  have e : 2^s = 2*2^(s-1) := (congrArg (fun i => 2^i) (widthSplit g).symm).trans (powJoin _ _)
  rw [e] at v
  have u : 2*(512*(s*L+13)) ≤ 2*2^(s-1) := by rw [← Rank.reassoc]; exact v
  rw [powJoin,Nat.mul_comm 512,Rank.reassoc]
  exact Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_left u (by decide))

#print axioms quadStep
#print axioms rowRoom
#print axioms leastCover
#print axioms rowBudget
end SatReview.Gen.Hist
