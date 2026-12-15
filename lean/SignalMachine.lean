import SignalIntegration
namespace SatReview.Gen.Hist.VM.Signal
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def machine (q : Chance) (m : Program) := Flow.join (Survey.machine q m) phase
variable {e : Nat}
theorem generated (g : CNF (e+1)) (q : Chance) (m : Program) (v : HistoryState)
    (h : Legal (Replay.params g q v) g) (sh : shrinking q (instanceAt q g) v)
    (l : fitsAddress q g) (r : Bank) :
    Executes (machine q m) (Survey.init g v r)
      (result (Replay.params g q v) g (Survey.keep g r)) := by
  have b := (validBase g q m l).left
  have t : LayoutOK (Replay.params g q v) := ⟨b.axis,b.pos,b.fits⟩
  exact Flow.link (Survey.built g q m v h sh r) (phaseOk _ _ _ h.src (Inspect.prior g q v h).right t)
theorem exact (g : CNF (e+1)) (q : Chance) (m : Program) (v : HistoryState)
    (h : Legal (Replay.params g q v) g) (sh : shrinking q (instanceAt q g) v)
    (l : fitsAddress q g) (r : Bank) (coins : Bits) :
    run (Flow.program (machine q m)) (VM.pack (arena (Survey.init g v r))) coins =
      (true,VM.pack (arena (result (Replay.params g q v) g (Survey.keep g r)))) :=
  Flow.execute (generated g q m v h sh l r) coins
#print axioms generated
#print axioms exact
end SatReview.Gen.Hist.VM.Signal
