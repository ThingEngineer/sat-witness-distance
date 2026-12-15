import YieldWordProgram
namespace SatReview.Gen.Hist.VM.DepthCalc
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def half : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n+2 => half n + 1
theorem bounds : ∀ n, 2*half n ≤ n ∧ n < 2*(half n+1)
  | 0 => ⟨by decide,by decide⟩
  | 1 => ⟨by decide,by decide⟩
  | n+2 => by
    have a := bounds n
    rw [half,Nat.mul_succ,Nat.mul_succ 2 (half n+1)]
    exact ⟨Nat.add_le_add_right a.left 2,Nat.succ_lt_succ (Nat.succ_lt_succ a.right)⟩
def reduce : Nat → Nat → Nat
  | 0,n => n
  | s+1,n => reduce s (half n)
theorem fits (s n k : Nat) : reduce s n < k ↔ n < 2^s*k := by
  induction s generalizing n with
  | zero => rw [reduce,Nat.pow_zero,Nat.one_mul]; exact Iff.rfl
  | succ s ih =>
    rw [reduce,Nat.pow_succ,Nat.mul_comm _ 2,Rank.reassoc]
    apply Iff.trans (ih _)
    constructor
    · intro h
      exact Nat.lt_of_lt_of_le (bounds n).right (Nat.mul_le_mul_left 2 h)
    intro h
    cases Nat.lt_or_ge (half n) (2^s*k) with
    | inl a => exact a
    | inr a => exact False.elim (Nat.not_le_of_gt h
        (Nat.le_trans (Nat.mul_le_mul_left 2 a) (bounds n).left))
#print axioms bounds
#print axioms fits
end SatReview.Gen.Hist.VM.DepthCalc
