import FlowDevice
namespace SatReview.Gen.Hist.VM.Cross
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem recordSize (g : Gate) (b : Bits) : 8 ≤ (Emit.recordBits g b).length := by
  rw [Emit.recordBits,fieldLen]
  have f (x : Wire) : 1 ≤ fieldCost x := Nat.succ_le_succ (Nat.zero_le _)
  exact Nat.add_le_add (f _) (Nat.add_le_add (f _) (Nat.add_le_add (f _)
    (Nat.add_le_add (f _) (Nat.le_add_left 4 _))))

theorem rowLimit (g : Gate) : (Emit.rows g).length ≤ 8 := by
  cases g with
  | alloc _ => exact (by decide : 1 ≤ 8)
  | raw _ _ _ => exact (by decide : 1 ≤ 8)
  | pin _ => exact (by decide : 2 ≤ 8)
  | bridge _ _ => exact (by decide : 4 ≤ 8)
  | logic _ _ _ _ => exact (by decide : 5 ≤ 8)
  | maj _ _ _ _ t =>
    cases t
    · exact (by decide : 7 ≤ 8)
    · exact (by decide : 6 ≤ 8)

theorem rowTape (gs : Gates) (g : Bits) :
    g.length+(Emit.expand gs).length ≤ (tape gs g).length := by
  induction gs generalizing g with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [Emit.expand,lenCat,← Nat.add_assoc,tape]
    apply Nat.le_trans _ (ih _)
    apply Nat.add_le_add_right
    rw [Nat.add_comm,recordShift]
    exact Nat.add_le_add_right (Nat.le_trans (rowLimit x)
      (Nat.le_trans (recordSize x []) (Nat.le_succ _))) _
#print axioms recordSize
#print axioms rowLimit
#print axioms rowTape
end SatReview.Gen.Hist.VM.Cross
