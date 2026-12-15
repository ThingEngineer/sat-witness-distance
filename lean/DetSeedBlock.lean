import DetSeedBack
namespace SatReview.Gen.Hist.VM.DetSeed
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def fixedWord (i : Nat) (w : Bits) : Piece :=
  ⟨loadBits (i+4) w,(Budget.fixed w.length).clock⟩
theorem fixedOk (x : Bank) (w : Bits) (r : Bank) :
    Executes (fixedWord x.length w) (x++([]::r)) (x++(w::r)) := by
  have a := Selector.loadRun (arena x) r w
  have e : (arena x).length = x.length+4 := rfl
  rw [e] at a
  exact Runs.grow a ((Budget.fixed w.length).covers _)

def constants (a b c : Bits) := Flow.join (fixedWord 44 a)
  (Flow.join (fixedWord 45 b) (fixedWord 46 c))
def front (y v f j w : Bits) : Bank := [[],y,v,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],f,j,w]

theorem constantsOk (y v f j w a b c : Bits) (r : Bank) :
    Executes (constants a b c) (front y v f j w ++ ([]::[]::[]::r))
      (front y v f j w ++ (a::b::c::r)) :=
  Flow.link (fixedOk (front y v f j w) a ([]::[]::r))
    (Flow.link (fixedOk (front y v f j w++[a]) b ([]::r))
      (fixedOk (front y v f j w++[a,b]) c r))
#print axioms fixedOk
#print axioms constantsOk
end SatReview.Gen.Hist.VM.DetSeed
