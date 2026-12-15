import AddressingArrange
import TabulatorControl
namespace SatReview.Gen.Hist.VM.Addressing
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {e : Nat}
def extra (t n y : Bits) (r : Bank) :=
  t::n::y::[false]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
def phase := Flow.join Arrange device
def result (d : Input) (f : CNF d.n) (n c : Nat) (r : Bank) :=
  let k := Walsh.addressWidth n
  initial (Signal.afterSignals d f) (Signal.digit (converted d).next) (addressBus d) k c
    (extra (Tabulator.table k n) (Roster.ticks n) (putCNF f []) r)
theorem align (d : Input) (f : CNF d.n) (n c : Nat) (r : Bank)
    (h : dim (putCNF f []) = n)
    (l : d.r = (Walsh.addressWidth n+Walsh.addressWidth n)*c+1) :
    Executes phase (Tabulator.result (putCNF f []) c (Tabulator.extraData d f r))
      (result d f n c r) := by
  let k := Walsh.addressWidth n
  let y := putCNF f []
  let x := (converted d).value
  let g := Signal.afterSignals d f
  let i := Signal.digit (converted d).next
  let t := Tabulator.table k n
  have z : x.length = (k+k)*c := by
    have a : x.reverse.length = d.r-1 := busSize d
    rw [Grove.reverseSize,l] at a
    exact a
  have b := ArrangeOk t (Roster.ticks k) (Roster.ticks n) (Roster.ticks c) y g i (Signal.data x) r
  have w := generated g i x k c (extra t (Roster.ticks n) y r) z
  rw [Tabulator.result,Schedule.width,h]
  exact Flow.link b w
def machine (q : Chance) (m : Program) := Flow.join (Tabulator.machine q m) phase
theorem full (g : CNF (e+1)) (q : Chance) (m : Program) (v : HistoryState)
    (h : Legal (Replay.params g q v) g) (sh : shrinking q (instanceAt q g) v)
    (l : fitsAddress q g) (r : Bank) :
    Executes (machine q m) (Survey.init g v r)
      (result (Replay.params g q v) g (Walsh.dimension (e+1) g.length) (Tabulator.copies q) r) :=
  Flow.link (Tabulator.full g q m v h sh l r)
    (align (Replay.params g q v) g (Walsh.dimension (e+1) g.length) (Tabulator.copies q) r (Tabulator.dimension g) (Walsh.packedBits g (Walsh.dimension (e+1) g.length) (Walsh.sideLength q)))
#print axioms align
#print axioms full
end SatReview.Gen.Hist.VM.Addressing
