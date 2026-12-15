import ForgeUnique
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
theorem cleanDigits {i t : Nat} (l : i ≤ t) : tidy (digits t i) := by
  induction t generalizing i with
  | zero => exact True.intro
  | succ t ih =>
    cases i with
    | zero => exact True.intro
    | succ i =>
      have k := digitsVal l
      rw [digits] at k ⊢
      refine ⟨ih (Nat.le_trans (Nat.le_of_lt_succ (halfSmaller i))
        (Nat.le_of_succ_le_succ l)),?_⟩
      intro e
      rw [e] at k
      cases h : ((i+1)%2 == 1) with
      | true => rfl
      | false => rw [h] at k; cases k

def up : Bits → Bits
  | [] => [true]
  | false::t => true::t
  | true::t => false::up t

theorem upEq (b : Bits) : up b = added b [] true := by
  have z (t : Bits) : added t [] false = t := by
    induction t with
    | nil => rfl
    | cons x t ih =>
      cases x <;> exact congrArg (List.cons _) ih
  induction b with
  | nil => rfl
  | cons x b ih =>
    cases x with
    | false => exact congrArg (List.cons true) (z b).symm
    | true => exact congrArg (List.cons false) ih

theorem upBinary (i : Nat) : up (binary i) = binary (i+1) := by
  rw [upEq]
  apply tidyUnique (cleanSum (cleanDigits (Nat.le_refl i)) (show tidy [] from True.intro) true)
    (cleanDigits (Nat.le_refl (i+1)))
  rw [addedVal,digitsVal (Nat.le_refl i),digitsVal (Nat.le_refl (i+1))]
  rfl
#print axioms cleanDigits
#print axioms upEq
#print axioms upBinary
end SatReview.Gen.Hist.VM.Forge
