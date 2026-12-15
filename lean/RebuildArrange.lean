import RebuildSetupC
namespace SatReview.Gen.Hist.VM.Rebuild
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def arrange := Flow.join SetupA (Flow.join SetupB SetupC)
def savedB (m j : Bits) (r : Bank) := []::[]::[]::[]::[]::m::[]::j::r
def forFlip (g i z o u x t body m j : Bits) (r : Bank) :=
  cellsLike g i z o u x [] ++ ((true::m)::[]::[]::t::body::(true::m)::savedB m j r)

theorem arrangeOk (body g i z o t u m x j : Bits) (r : Bank) :
    Executes arrange (SetupAInput body g i z o t u m x j r)
      (forFlip g i z o u x t body m j r) :=
  Flow.link (SetupAOk body g i z o t u m x j r)
    (Flow.link (SetupBOk g i body z o t u m x j r) (SetupCOk g i z o u x t body m j r))

def mixed (a : Flow.Data) :=
  Splice.body (divided a).value.fst (Cross.found a).value (a.n+1) a.j
def staged (a : Flow.Data) (g : Bits) (r : Bank) :=
  forFlip (Cross.after a g) (valKey (Cross.found a).next) (valKey (a.e+1)) (valKey (a.e+2))
    (Forge.binary (a.m.q*a.m.kept.length)) (Trial.pack a.x.reverse [])
    (Forge.binary (a.m.q*2^a.j)) (Trial.pack (mixed a) []) (Roster.ticks a.n)
    (Roster.ticks a.j) r

theorem position (a : Flow.Data) (g : Bits) (r : Bank) :
    Executes arrange (Cross.ready a g r) (staged a g r) :=
  arrangeOk (Trial.pack (mixed a) []) (Cross.after a g) (valKey (Cross.found a).next)
    (valKey (a.e+1)) (valKey (a.e+2)) (Forge.binary (a.m.q*2^a.j))
    (Forge.binary (a.m.q*a.m.kept.length)) (Roster.ticks a.n) (Trial.pack a.x.reverse [])
    (Roster.ticks a.j) r
#print axioms arrangeOk
#print axioms position
end SatReview.Gen.Hist.VM.Rebuild
