import ReplayComplete
namespace SatReview.Gen.Hist.VM.Replay
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem historyRows (d : Input) :
    Emit.expand (Series.logH (job d) d.maps.length) = (Series.history (job d)).rows := by
  have h := Series.lastLog (job d)
  exact (congrArg Emit.expand h).trans (historyTrace _ _ _ _ _ _)

theorem meaning {d : Input} {g : CNF d.n} (l : Legal d g) (a : Env)
    (pins : Pins (consts d.extra) a) (rank : readRank a d.extra < d.limit)
    (ok : valid a (Emit.expand (Series.logH (job d) d.maps.length))) :
    let out := (Series.history (job d)).value
    out.length = d.w ∧ unsigned a out = rebuild d.r d.maps (readRank a d.extra) := by
  have c : Pins (constants d.extra) a := by rw [constantsAt]; exact pins
  have u := extendedValue d.extra a c
  have v : unsigned a (extended d.extra) < d.limit := by rw [u]; exact rank
  have fit := roomForInitial d
  rw [historyRows] at ok
  have h := historyValue l.maps (i:=lengthID d.extra) (Nat.lt_of_lt_of_le (Nat.succ_pos _)
    (before d).allocated) pins l.room fit (extendedSize d.extra) v ok
  rw [u] at h
  exact h
#print axioms historyRows
#print axioms meaning
end SatReview.Gen.Hist.VM.Replay
