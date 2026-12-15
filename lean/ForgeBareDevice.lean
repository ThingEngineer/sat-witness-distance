import ForgeBareSize
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def streamFee := applyBudget fromStreams.paid.clock ((Budget.fixed 3).mul Budget.size)
def streamBuilder := timedDevice fromStreams.code streamFee.clock

theorem measuredPrice : price measure = ⟨52,2⟩ := rfl
theorem streamPrice : price fromStreams = ⟨1852,3⟩ := by
  rw [fromStreams,seqC,measuredPrice,schedulePrice]
  rfl
theorem streamCubic : streamFee.clock = ⟨118528,3⟩ := by
  have h := streamPrice
  unfold price at h
  unfold streamFee
  rw [h]
  rfl
theorem streamDegree : streamBuilder.clock.power = 6 := by
  have h : (tightFee streamFee.clock).clock.power = 6 := by rw [streamCubic]; rfl
  exact h

theorem streamRegister (x : Input) (r : Bank) :
    let a := arena (streams x r)
    Runs fromStreams.code a (streamFee.clock.bound (pack a).length) (arena (result x r)) := by
  let s := (pack (arena (streams x r))).length
  have v := streamSize x r
  have h := directOk x r v.left v.right.left v.right.right.left v.right.right.right
  have z : fromStreams.bill (3*s) ≤ streamFee.clock.bound s :=
    Nat.le_trans (fromStreams.paid.covers (3*s)) (streamFee.covers s)
  exact h.sound.grow z

theorem streamExact (x : Input) (r : Bank) (coins : Bits) :
    run streamBuilder (pack (arena (streams x r))) coins =
      (true,pack (arena (result x r))) :=
  timedDeviceRun (streamRegister x r) streamFee.clock (Nat.le_refl _) coins
#print axioms measuredPrice
#print axioms streamPrice
#print axioms streamCubic
#print axioms streamDegree
#print axioms streamRegister
#print axioms streamExact
end SatReview.Gen.Hist.VM.Forge
