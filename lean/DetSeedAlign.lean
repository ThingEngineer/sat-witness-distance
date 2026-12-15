import DetSeedBlock
namespace SatReview.Gen.Hist.VM.DetSeed
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def align (a u t : Bits) :=
  Flow.join Front (Flow.join Center (Flow.join Back (constants a u t)))

theorem alignOk (y v f o j l g p c k b a u t : Bits) (r : Bank) :
    Executes (align a u t) (FrontInput y v f o j l g p c k b r)
      (front y v f j b ++ (a::u::t::l::g::o::p::c::k::r)) :=
  Flow.link (FrontOk y v f o j l g p c k b r)
    (Flow.link (CenterOk y v o l g p c k f j b r)
      (Flow.link (BackOk y v p c k f j b l g o r)
        (constantsOk y v f j b a u t _)))

def blanks (r : Bank) : Bank := []::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
def build := Flow.join Prep (Flow.join Launch.seed (Flow.join Copy widen))

theorem buildOk (y s w n b l g p c : Bits) (j k : Nat) (r : Bank) :
    Executes build (PrepInput y s w n (Roster.ticks j) b l g p c (Roster.ticks k)
      ([]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r))
      (FrontInput y (putNumber (2^k) [false]) (markers j y) (ones j)
        (Roster.ticks j) l g p c (Roster.ticks k) b r) :=
  Flow.link (PrepOk _ _ _ _ _ _ _ _ _ _ _ _)
    (Flow.link (Launch.seedOk [] y [] [] k [] [] [] (Roster.ticks j) _)
      (Flow.link (CopyOk y (Roster.ticks j) (putNumber (2^k) [false]) l g p c (Roster.ticks k) b _)
        (widenOk y (putNumber (2^k) [false]) j _)))
#print axioms alignOk
#print axioms buildOk
end SatReview.Gen.Hist.VM.DetSeed
