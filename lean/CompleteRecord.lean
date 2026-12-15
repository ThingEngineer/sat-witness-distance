import CompleteAssemble
namespace SatReview.Gen.Hist.VM.Complete
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def pad (r : Bank) : Bank := []::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
def result (d : Input) (r : Bank) :=
  Emit.start (Emit.encode (gatesFor d) (record d).value) (pad r)
theorem finish (d : Input) (f : CNF d.n) (n c : Nat) (r : Bank)
    (h : d.source = unpack f) (w : d.axes = Panels.pairs (Columns.tableAt n) c) :
    Executes assemble (Panels.output d f n c r) (result d r) := by
  let b := Columns.tableAt n
  let i := (converted d).next
  let xs := addressBus d
  let v := Panels.done b xs i c
  rw [result,← Panels.encoding d f h b c w]
  exact assembleOk v.value (Panels.printed b xs i c (Signal.afterSignals d f))
    (Signal.digit v.next) [false] (Duplex.ticks b) (Duplex.enc b)
    (Duplex.dim b) (putCNF f []) (pad r)
def writer (q : Chance) (m : Program) := Flow.join (Panels.machine q m) assemble
variable {e : Nat}
theorem records (g : CNF (e+1)) (q : Chance) (m : Program) (v : HistoryState)
    (h : Legal (Replay.params g q v) g) (sh : shrinking q (instanceAt q g) v)
    (l : fitsAddress q g) (r : Bank) :
    Executes (writer q m) (Survey.init g v r) (result (Replay.params g q v) r) :=
  Flow.link (Panels.full g q m v h sh l r)
    (finish (Replay.params g q v) g (Walsh.dimension (e+1) g.length) (Tabulator.copies q) r h.src rfl)
theorem exactRecord (g : CNF (e+1)) (q : Chance) (m : Program) (v : HistoryState)
    (h : Legal (Replay.params g q v) g) (sh : shrinking q (instanceAt q g) v)
    (l : fitsAddress q g) (r : Bank) (coins : Bits) :
    run (Flow.program (writer q m)) (VM.pack (arena (Survey.init g v r))) coins =
      (true,VM.pack (Emit.loaded (Replay.params g q v) (pad r))) :=
  Flow.execute (records g q m v h sh l r) coins
#print axioms finish
#print axioms records
#print axioms exactRecord
end SatReview.Gen.Hist.VM.Complete
