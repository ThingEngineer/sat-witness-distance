import FlowRoute
namespace SatReview.Gen.Hist.VM.Flow
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
structure Data where
  e : Nat
  i : Nat
  n : Nat
  x : Bus
  m : MapData
  j : Nat

def plan (a : Data) : Divider.Plan := ⟨a.e,a.i,a.n,a.m.kept.length,a.x⟩
def entry (a : Data) (g : Bits) (r : Bank) :=
  retainInput (Forge.binary a.m.q) (Mask.table a.m.kept) (Roster.ticks a.j) g (valKey a.i)
    (valKey (a.e+1)) (valKey (a.e+2)) (Trial.pack a.x.reverse []) (Roster.ticks a.n) r
def saved (a : Data) (r : Bank) :=
  Forge.binary (a.m.q*2^a.j)::Forge.binary (a.m.q*a.m.kept.length)::Mask.table a.m.kept::
    Roster.ticks a.j::Trial.pack a.x.reverse []::r

def front := join setup divideP
theorem frontOk {a : Data} {g : Bits} (h : Divider.Framed (plan a) g) (r : Bank) :
    Executes front (entry a g r) (Divider.endD (plan a) g (saved a r)) :=
  link (setupOk a.m.q a.j a.m.kept g (valKey a.i) (valKey (a.e+1)) (valKey (a.e+2))
    (Trial.pack a.x.reverse []) (Roster.ticks a.n) r) (divRuns h (saved a r))
#print axioms frontOk
end SatReview.Gen.Hist.VM.Flow
