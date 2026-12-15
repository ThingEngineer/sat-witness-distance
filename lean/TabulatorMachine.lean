import TabulatorClear
namespace SatReview.Gen.Hist.VM.Tabulator
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {e : Nat}
def extraData (d : Input) (g : CNF d.n) (r : Bank) :=
  Signal.afterSignals d g::Signal.digit (converted d).next::Signal.data (converted d).value::
    []::[]::[]::[]::r
def copies (q : Chance) := square (Walsh.sideLength q)
def phase (q : Chance) := Flow.join Clear (device (Tabulator.copies q))
def machine (q : Chance) (m : Program) := Flow.join (Signal.machine q m) (phase q)
def ready (g : CNF (e+1)) (q : Chance) (v : HistoryState) (r : Bank) :=
  result (putCNF g []) (Tabulator.copies q) (extraData (Replay.params g q v) g r)
theorem full (g : CNF (e+1)) (q : Chance) (m : Program) (v : HistoryState)
    (h : Legal (Replay.params g q v) g) (sh : shrinking q (instanceAt q g) v)
    (l : fitsAddress q g) (r : Bank) :
    Executes (machine q m) (Survey.init g v r) (Tabulator.ready g q v r) := by
  let d := Replay.params g q v
  let y := putCNF g []
  have a := Signal.generated g q m v h sh l r
  have b := ClearOk (Signal.afterSignals d g) (Signal.digit (converted d).next) (valKey d.r)
    (Signal.data (converted d).value) y (Roster.ticks (Schedule.width y)) r
  have t := generated (Tabulator.copies q) y (extraData d g r)
  exact Flow.link a (Flow.link b t)
theorem exact (g : CNF (e+1)) (q : Chance) (m : Program) (v : HistoryState)
    (h : Legal (Replay.params g q v) g) (sh : shrinking q (instanceAt q g) v)
    (l : fitsAddress q g) (r : Bank) (coins : Bits) :
    run (Flow.program (machine q m)) (VM.pack (arena (Survey.init g v r))) coins =
      (true,VM.pack (arena (Tabulator.ready g q v r))) :=
  Flow.execute (full g q m v h sh l r) coins
theorem dimension (g : CNF (e+1)) :
    dim (putCNF g []) = Walsh.dimension (e+1) g.length := by
  rw [dim,Schedule.span,countExact]
  rfl
#print axioms full
#print axioms exact
#print axioms dimension
end SatReview.Gen.Hist.VM.Tabulator
