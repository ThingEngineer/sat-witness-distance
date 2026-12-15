import InspectLaunch
namespace SatReview.Gen.Hist.VM.Inspect
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def prog (d : Input) := Series.history (Replay.job d)
def tapeAt (d : Input) := Series.full (Replay.job d) (prefixTape d)
def req (d : Input) (f : CNF d.n) : Resolve.Request d.n :=
  ⟨consts d.extra,(prog d).value,(prog d).next,f⟩

theorem lastInfo {n L : Nat} {f : CNF n} {a : Series.JobH} {b : Bits}
    (h : Series.Valid a b f L) :
    (Series.history a).value.length = a.n+1 ∧
    Rebuild.positiveBus (Series.history a).value ∧
    (Series.history a).next ≤ (Series.full a b).length := by
  have t := (Series.invariant h a.maps.length).frame
  rw [Series.traceH,Series.lastLog] at t
  exact ⟨t.exactLength,t.signs,t.written⟩

variable {e : Nat} {g : CNF (e+1)} {q : Chance} {v : HistoryState}
theorem prior (g : CNF (e+1)) (q : Chance) (v : HistoryState)
    (h : Legal (Replay.params g q v) g) :
    let d := Replay.params g q v
    (prog d).value.length = d.w ∧ Resolve.Legal (req d g) (tapeAt d) := by
  let d := Replay.params g q v
  have t := lastInfo (Replay.validJob g q v h)
  have l : (prog d).value.length = d.w := t.left
  exact ⟨l,Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_of_eq l.symm),t.right.left,
    rfl,rfl,h.width,t.right.right⟩
#print axioms lastInfo
#print axioms prior
end SatReview.Gen.Hist.VM.Inspect
