import TabulatorFinish
namespace SatReview.Gen.Hist.VM.Tabulator
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def table (k n : Nat) := Matrix.stream k (Walsh.table k n).rows.enum
def buffer (s : Bits) (r : Bank) := []::[]::[]::[]::[]::[]::[]::s::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
def build := Flow.join Least.device (Flow.join Launch (Flow.join Character.writer Finish))
theorem buildOk (k n : Nat) (r : Bank) (h : Walsh.triples n < 2^k) :
    Executes build (Least.seeds k n (Roster.ticks k::r))
      (buffer (Tabulator.table k n) (Roster.ticks k::r)) := by
  let xs := Walsh.buildCodes k n
  let u := Roster.ticks k
  let a := Character.codes k xs
  let b := Roster.ticks (2^k)
  let s := Character.encoded k xs
  have p := Least.generated k n (u::r) h
  have q := LaunchOk a (tally k) (ones k) b u r
  have t := Character.complete k xs ([]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::u::r)
  have v := FinishOk a s u r
  rw [Tabulator.table,← Character.target]
  exact Flow.link p (Flow.link q (Flow.link t v))
def setup (c : Nat) := Tabulator.plan (getWidth.exp Schedule.rowFee) getDim getWidth (Calc.const c)
def device (c : Nat) := Flow.join (Tabulator.setup c) build
def result (y : Bits) (c : Nat) (r : Bank) :=
  buffer (Tabulator.table (Schedule.width y) (dim y)) (keep y (Schedule.width y) (dim y) c r)
theorem generated (c : Nat) (y : Bits) (r : Bank) :
    Executes (device c) (Tabulator.start y r) (result y c r) :=
  Flow.link (planOk (getWidth.exp Schedule.rowFee) getDim getWidth (Calc.const c) y r)
    (buildOk (Schedule.width y) (dim y) (Roster.ticks (dim y)::Roster.ticks c::y::r)
      (Walsh.widthRoom (dim y)))
#print axioms buildOk
#print axioms generated
end SatReview.Gen.Hist.VM.Tabulator
