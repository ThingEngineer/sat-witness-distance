import ReplayInitial
namespace SatReview.Gen.Hist.VM.Replay
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def restG (d : Input) :=
  let p := consts d.extra
  let a := Series.history (job d)
  let b := checkSource p a.value d.source a.next
  (checkLog p a.value d.source a.next).gates ++
    (Gate.pin b.value :: (scoringLog (rankBus d.extra) d.r d.axes b.next).gates)

theorem continuation (d : Input) :
    Emit.encode (gatesFor d) (record d).value = outputBits (record d).value
      (tape (restG d) (Series.full (job d) (prefixTape d))) := by
  rw [← continueTape,completeTape,remainder,later]
  dsimp only
  rw [tapeJoin]
  rfl

theorem tapeSmall (d : Input) :
    (Series.full (job d) (prefixTape d)).length ≤ 18*(ownerBits (owners d)).length+1 := by
  have h := sizeAt d
  rw [continuation] at h
  let t := Series.full (job d) (prefixTape d)
  let u := tape (restG d) t
  have l : t.length ≤ u.length := Nat.le_trans (Nat.le_add_right _ _) (Cross.rowTape _ _)
  exact Nat.le_trans l (Nat.le_trans (Nat.le_succ _)
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (outputLower _ _) h)))
#print axioms continuation
#print axioms tapeSmall
end SatReview.Gen.Hist.VM.Replay
