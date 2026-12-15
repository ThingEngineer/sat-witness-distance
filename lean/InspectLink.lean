import InspectTurn
namespace SatReview.Gen.Hist.VM.Inspect
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def prepare := Flow.join LoadA (Flow.join LoadB (Flow.join flipP Launch))
def reserve (j f : Bits) (r : Bank) := []::[]::[]::[]::tail j f r
theorem align (g i z o j f : Bits) (xs : Bus) (m : Nat) (r : Bank)
    (h : Rebuild.positiveBus xs) (l : xs.length = m+1) :
    Executes prepare
      (Rebuild.home g i z o (Splice.buf xs.reverse) (Roster.ticks m) j (f::[]::r))
      (g::i::o::z::Splice.buf xs::[]::[]::[]::f::[]::[]::reserve j f r) := by
  let x := Splice.buf xs.reverse
  let t := Roster.ticks m
  have a := LoadAOk j g i z o x t f r
  have b := LoadBOk g i z o j x t f r
  have c := turn g i z o xs (tail j f r) h
  rw [port,l] at c
  have d := LaunchOk g i z o (Splice.buf xs) j f r
  exact Flow.link a (Flow.link b (Flow.link c d))

def kept (d : Input) (f : CNF d.n) (r : Bank) :=
  reserve (Roster.ticks d.r) (putCNF f []) r

theorem position (d : Input) (f : CNF d.n) (r : Bank)
    (h : Rebuild.positiveBus (prog d).value) (l : (prog d).value.length = d.w) :
    Executes prepare (Series.output (Replay.job d) (prefixTape d) (putCNF f []) r)
      (Resolve.entry (req d f) (tapeAt d) (kept d f r)) :=
  align (tapeAt d) (valKey (prog d).next) (valKey (d.extra+1)) (valKey (d.extra+2))
    (Roster.ticks d.r) (putCNF f []) (prog d).value (d.extra+2) r h l
#print axioms align
#print axioms position
end SatReview.Gen.Hist.VM.Inspect
