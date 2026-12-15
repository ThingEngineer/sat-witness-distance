import EmitGateSpan
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
theorem readPrice : Forge.price receiveKey = ⟨20,1⟩ := rfl
theorem restorePrice : Forge.price restoreKey = ⟨16,1⟩ := rfl

theorem reading (xs : Signals) (g u : Bits) (p : Bool) (r : Bank) :
    Span 0 receiveKey (22*spareWeight xs) (prepare (outputBits xs g) u p r)
      (prepare (false::g) (pending xs u) (parity xs p) r) := by
  induction xs generalizing p u with
  | nil => exact Span.idle _ _ _
  | cons x xs ih =>
    have a := receiveOne (outKey x) (outputBits xs g) u p r (Nat.le_refl _)
    have b := ih (token (outKey x) u) (!p)
    rw [toggle x] at b
    rw [spareWeight,Nat.mul_add]
    exact (priced a readPrice).plus b

theorem restoring (xs : Signals) (g u : Bits) (ys : Bus) (r : Bank) :
    Span 5 restoreKey (18*spareWeight xs) (drain g (pending xs u) (ownerBits ys) r)
      (drain g u (ownerBits (xs.map liftA ++ ys)) r) := by
  induction xs generalizing u with
  | nil => exact Span.idle _ _ _
  | cons x xs ih =>
    have a := ih (token (outKey x) u)
    have b := restoreOne (outKey x) g u (ownerBits (xs.map liftA ++ ys)) r (Nat.le_refl _)
    rw [spareWeight,Nat.mul_add,Nat.add_comm]
    exact a.plus (priced b restorePrice)
#print axioms readPrice
#print axioms restorePrice
#print axioms reading
#print axioms restoring
end SatReview.Gen.Hist.VM.Emit
