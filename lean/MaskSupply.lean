import MaskMaskOne
namespace SatReview.Gen.Hist.VM.Mask
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy
def supplies (d : Nat) (ys : List Nat) (f : Nat → Nat) (k n : Nat) :=
  ys.length ≤ n ∧ ∀ u, u < n →
    ys.getD u 0 = f (k+u) ∧ (Forge.binary (ys.getD u 0)).length ≤ d

theorem tailField (ys : List Nat) (u : Nat) :
    (ys.drop 1).getD u 0 = ys.getD (u+1) 0 := by
  cases ys with
  | nil => cases u <;> rfl
  | cons _ _ => rfl

theorem advanceSupply {d k n : Nat} {ys : List Nat} {f : Nat → Nat}
    (h : supplies d ys f k (n+1)) : supplies d (ys.drop 1) f (k+1) n := by
  constructor
  · cases ys with
    | nil => exact Nat.zero_le _
    | cons _ _ => exact Nat.le_of_succ_le_succ h.left
  · intro u l
    rw [tailField,Nat.add_assoc,Nat.add_comm 1 u]
    exact h.right (u+1) (Nat.succ_lt_succ l)

theorem firstValue {d k n : Nat} {ys : List Nat} {f : Nat → Nat}
    (h : supplies d ys f k (n+1)) :
    ys.getD 0 0 = f k ∧ (Forge.binary (ys.getD 0 0)).length ≤ d :=
  h.right 0 (Nat.succ_pos _)
#print axioms tailField
#print axioms advanceSupply
#print axioms firstValue
end SatReview.Gen.Hist.VM.Mask
