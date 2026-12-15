import ReachCap
namespace SatReview.Gen.Hist
open Names
def slackEnough (r : Radius) (N s : Nat) := ∀ h, r N h → 2*h ≤ N+s

theorem slackHalf (N : Nat) : slackEnough Half N 0 := by
  intro h near
  rw [Nat.mul_comm,Nat.mul_succ,Nat.mul_one]
  exact near

theorem powBaseLe {i j : Nat} (h : i ≤ j) (b : Nat) : Nat.pow i b ≤ Nat.pow j b := by
  induction b with
  | zero => exact Nat.le_refl _
  | succ b ih => exact Nat.mul_le_mul ih h

theorem slackBeyond (e : Exponent) (N s : Nat)
    (gap : Nat.pow 2 e.b * Nat.pow N e.a < Nat.pow (s+1) e.b) :
    slackEnough (Beyond e) N s := by
  intro h near
  cases near with
  | inl half => exact Nat.le_trans (slackHalf N h half) (Nat.le_add_right _ _)
  | inr margin =>
    rw [Nat.mul_comm,Nat.mul_succ,Nat.mul_one]
    cases Nat.lt_or_ge (N+s) (h+h) with
    | inr ge => exact ge
    | inl lt =>
      have no := Nat.lt_of_le_of_lt margin gap
      have hl := Nat.le_trans (Nat.le_add_right N s) (Nat.le_of_lt lt)
      have eq := cancelSub hl
      rw [Nat.add_comm] at eq
      have a : s+1 ≤ h+h-N := Rank.cancelLt (a:=N) (by rw [eq]; exact lt)
      exact False.elim (Nat.not_le_of_gt no (powBaseLe a e.b))

theorem explainsRadius {r : Radius} (d : Input) (z : Word (owners d).length)
    {s : Nat} (b : slackEnough r (owners d).length s)
    (near : Close r (formula d) z) : Explains d z s := by
  cases near with
  | intro v h => exact ⟨v,h.left,b _ h.right⟩

#print axioms slackHalf
#print axioms powBaseLe
#print axioms slackBeyond
#print axioms explainsRadius
end SatReview.Gen.Hist
