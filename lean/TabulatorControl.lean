import TabulatorMachine
namespace SatReview.Gen.Hist.VM.Tabulator
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def sample (k n c : Nat) :=
  Flow.join Clear (Flow.join (Tabulator.plan (Calc.const (2^k)) (Calc.const n)
    (Calc.const k) (Calc.const c)) build)
theorem sampleOk (k n c : Nat) (g i j x y w : Bits) (r : Bank) (h : Walsh.triples n < 2^k) :
    Executes (sample k n c) (ClearInput g i j x y w r)
      (buffer (Tabulator.table k n) (keep y k n c (g::i::x::[]::[]::[]::[]::r))) :=
  Flow.link (ClearOk g i j x y w r)
    (Flow.link (planOk (Calc.const (2^k)) (Calc.const n) (Calc.const k) (Calc.const c)
      y (g::i::x::[]::[]::[]::[]::r))
      (buildOk k n (Roster.ticks n::Roster.ticks c::y::g::i::x::[]::[]::[]::[]::r) h))
#print axioms sampleOk
end SatReview.Gen.Hist.VM.Tabulator
