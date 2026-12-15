import CrossShape
namespace SatReview.Gen.Hist.VM.Cross
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def middle := Flow.join Clean Fit
def suffix (a : Flow.Data) (g : Bits) (r : Bank) :=
  []::after a g::valKey (found a).next::[]::[]::[]::[]::[]::[]::[]::[]::
  valKey (a.e+1)::valKey (a.e+2)::Forge.binary (a.m.q*2^a.j)::
  Forge.binary (a.m.q*a.m.kept.length)::[]::Roster.ticks a.n::Trial.pack a.x.reverse []::
  Roster.ticks a.j::r

def atBody (a : Flow.Data) (g : Bits) (r : Bank) :=
  Splice.entry (divided a).value.fst (found a).value (a.n+1) a.j (suffix a g r)
theorem midOk (a : Flow.Data) (g : Bits) (r : Bank) :
    Executes middle (answer a g (Roster.ticks a.j::r)) (atBody a g r) := by
  let i := valKey (found a).next
  let low := Trial.pack (found a).value.reverse []
  let z := valKey (a.e+1)
  let o := valKey (a.e+2)
  let t := Forge.binary (a.m.q*2^a.j)
  let u := Forge.binary (a.m.q*a.m.kept.length)
  let q := Trial.pack (divided a).value.fst []
  let m := Roster.ticks a.n
  let x := Trial.pack a.x.reverse []
  let j := Roster.ticks a.j
  have b := CleanOk (after a g) i low (Canopy.saved a.j (divided a).next)
    (Roster.ticks (2^a.j)) (Mask.table a.m.kept)
    (Trial.pack ((divided a).value.snd.drop a.j) []) z o t u q m x j r
  exact Flow.link b (FitOk low (after a g) i z o t u q m x j r)
#print axioms midOk
end SatReview.Gen.Hist.VM.Cross
