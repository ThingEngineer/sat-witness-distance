import EmitRatio
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
theorem tokenBound (w : Wire) (tail : Bus) :
    fieldCost w+(ownerBits tail).length ≤ (ownerBits (w::tail)).length := by
  rw [ownerBits,token,List.length_cons,packetLen]
  exact Nat.le_succ _

theorem slotBound (rs : Rows) (tail : Bus) :
    massRows rs + (ownerBits tail).length ≤ (ownerBits (Gen.slots rs tail)).length := by
  induction rs with
  | nil => rw [massRows,Nat.zero_add]; exact Nat.le_refl _
  | cons a rs ih =>
    have step (w : Wire) {n : Nat} {ys : Bus} (h : n ≤ (ownerBits ys).length) :=
      Nat.le_trans (Nat.add_le_add_left h (fieldCost w)) (tokenBound w ys)
    have skip (w : Wire) {n : Nat} {ys : Bus} (h : n ≤ (ownerBits ys).length) :=
      Nat.le_trans (Nat.le_add_left _ _) (step w h)
    rw [massRows,sizeOfRow,Nat.add_assoc,Nat.add_assoc,Nat.add_assoc]
    exact step a.x (step a.y (step a.z (skip a.x (skip a.y (skip a.z ih)))))

theorem outOver (xs : Signals) (ys : Bus) (t : Bits) :
    (outputBits xs t).length ≤ (ownerBits (xs.map liftA ++ ys)).length + t.length := by
  induction xs with
  | nil =>
    have a : 1 ≤ (ownerBits ys).length := Nat.le_trans (Nat.le_add_right _ _) (enoughBits _)
    rw [outputBits,List.length_cons,Nat.add_comm]
    exact Nat.add_le_add_left a _
  | cons x xs ih =>
    rw [outputLen,show (x::xs).map liftA ++ ys = liftA x :: (xs.map liftA ++ ys) from rfl,ownerBits,token,List.length_cons,
      packetLen,Nat.succ_add _ t.length,Nat.add_assoc _ _ t.length]
    exact Nat.succ_le_succ (Nat.add_le_add_left ih _)
#print axioms tokenBound
#print axioms slotBound
#print axioms outOver
end SatReview.Gen.Hist.VM.Emit
