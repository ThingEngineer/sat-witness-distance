import TableEntries
namespace SatReview.Gen.Hist.Walsh
open Names
-- Count upward, stopping at the first width with enough rows.
def findWidth (m : Nat) : Nat → Nat → Nat
  | 0,k => k
  | t+1,k => if 2^k < m then findWidth m t (k+1) else k

theorem scanWidth (m t k : Nat) (small : ∀ j, j < k → 2^j < m) :
    let v := findWidth m t k
    (v = k+t ∨ m ≤ 2^v) ∧ ∀ j, j < v → 2^j < m := by
  induction t generalizing k with
  | zero => exact ⟨Or.inl rfl,small⟩
  | succ t ih =>
    rw [findWidth]
    cases Nat.lt_or_ge (2^k) m with
    | inl h =>
      rw [if_pos h]
      have a : k+(t+1) = k+1+t := by rw [Nat.add_comm t 1,Nat.add_assoc]
      rw [a]
      exact ih (k+1) (fun _ hj => Nat.lt_of_le_of_lt (powMono (Nat.le_of_lt_succ hj)) h)
    | inr h =>
      rw [if_neg (fun e => Nat.not_le_of_gt e h)]
      exact ⟨Or.inr h,small⟩

theorem expLarge (m : Nat) : m < 2^m := by
  induction m with
  | zero => exact powPos 0
  | succ m ih =>
    rw [Nat.pow_succ,Nat.mul_comm,twiceN]
    exact Nat.add_le_add ih (powPos _)

def targetRows (d : Nat) := 2*triples (d+1)
def addressWidth (d : Nat) := findWidth (targetRows d) (targetRows d) 0

theorem leastWidth (d : Nat) :
    targetRows d ≤ 2^addressWidth d ∧ ∀ j, j < addressWidth d → 2^j < targetRows d := by
  have u := scanWidth (targetRows d) (targetRows d) 0 (fun j h => False.elim (Nat.not_lt_zero j h))
  refine ⟨?_,u.right⟩
  cases u.left with
  | inr h => exact h
  | inl e => rw [addressWidth,e,Nat.zero_add]; exact Nat.le_of_lt (expLarge _)

theorem targetPositive (d : Nat) : 0 < triples (d+1) :=
  Nat.mul_pos (Nat.zero_lt_succ _) (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))

theorem widthRoom (d : Nat) : triples d < 2^addressWidth d := by
  have p := Nat.add_lt_add_left (targetPositive d) (triples (d+1))
  rw [Nat.add_zero,← twiceN] at p
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (triplesMono (Nat.le_succ _)) p) (leastWidth d).left

theorem widthCost (d : Nat) : 2^addressWidth d < 4*triples (d+1) := by
  cases e : addressWidth d with
  | zero =>
    have t := Nat.mul_le_mul_left 4 (show 1 ≤ triples (d+1) from targetPositive d)
    exact Nat.lt_of_lt_of_le (by decide) t
  | succ j =>
    have u := (leastWidth d).right j (by rw [e]; exact Nat.lt_succ_self j)
    rw [Nat.pow_succ,Nat.mul_comm]
    have h := Nat.mul_lt_mul_of_pos_left u (by decide : 0 < 2)
    rw [targetRows,← Rank.reassoc] at h
    exact h
#print axioms scanWidth
#print axioms expLarge
#print axioms leastWidth
#print axioms targetPositive
#print axioms widthRoom
#print axioms widthCost
end SatReview.Gen.Hist.Walsh
