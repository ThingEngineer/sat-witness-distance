import ForgeAxisMeter
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
theorem compileM (d : Input) : Meter (Gen.compile d) := by
  unfold Gen.compile
  apply seqM (allocM _)
  intro inputs
  apply seqM (forceM _)
  intro _
  apply seqM (forceM _)
  intro _
  apply seqM (plusM _ _ _ _ _)
  intro _
  apply seqM (forceM _)
  intro _
  apply seqM (historyM _ _ _ _ _)
  intro _
  apply seqM (checkM _ _ _)
  intro _
  apply seqM (forceM _)
  exact fun _ => scoringM _ _ _

theorem growth (d : Input) :
    (record d).next ≤ 1+(record d).rows.length := compileM d 1

theorem rowCount (d : Input) : (record d).rows.length ≤ (owners d).length := by
  have h := Nat.mul_le_mul_right (record d).rows.length (show 1 ≤ 6 by decide)
  rw [Nat.one_mul] at h
  rw [totalPositions]
  exact Nat.le_trans h (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
#print axioms compileM
#print axioms growth
#print axioms rowCount
end SatReview.Gen.Hist.VM.Forge
