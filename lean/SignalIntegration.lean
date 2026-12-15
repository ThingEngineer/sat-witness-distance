import SignalBoundary
namespace SatReview.Gen.Hist.VM.Signal
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def reserved (y : Bits) (r : Bank) := []::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::y::[]::r
def result (d : Input) (f : CNF d.n) (r : Bank) :=
  afterSignals d f::digit (converted d).next::valKey d.r::data (converted d).value::
    []::reserved (putCNF f []) r
def phase := Flow.join Arrange writer
theorem phaseOk (d : Input) (f : CNF d.n) (r : Bank) (h : d.source = unpack f)
    (u : Resolve.Legal (Inspect.req d f) (Inspect.tapeAt d)) (l : LayoutOK d) :
    Executes phase (Inspect.finished d f r) (result d f r) := by
  have a := ArrangeOk (Inspect.readyTape d f) (valKey (Inspect.nextKey d f))
    (digitsOf (Resolve.checked (Inspect.req d f)).value) (digitsOf (consts d.extra).zero)
    (Splice.buf (Inspect.prog d).value) (Roster.ticks d.r)
    ([]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::putCNF f []::[]::r)
  have b : (d.r-1)+1 = d.r := cancelSub l.pos
  have k : d.r-1 ≤ d.extra := Nat.le_of_succ_le_succ
    (Nat.le_trans (Nat.le_of_eq b) l.fits)
  have z : 0 < cutoff d := Nat.lt_of_lt_of_le (Nat.succ_pos d.extra) (cutBound d)
  have w := Inspect.freshBound d f u
  rw [sameKey d f h] at w
  have t := runCode (Inspect.readyTape d f) (reserved (putCNF f []) r) z w k
  rw [input,state,desk,b,← cursor] at t
  have x : Executes Arrange (Inspect.finished d f r)
      (Inspect.readyTape d f::valKey (Inspect.nextKey d f)::[]::[]::Roster.ticks d.r::
        reserved (putCNF f []) r) := a
  rw [sameKey d f h] at x
  exact Flow.link x t
#print axioms phaseOk
end SatReview.Gen.Hist.VM.Signal
