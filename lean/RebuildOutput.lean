import RebuildClean
namespace SatReview.Gen.Hist.VM.Rebuild
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def tailG (a : Flow.Data) (w : Nat) :=
  (tailLog (consts a.e) w (a.m.q*a.m.kept.length) (a.m.q*2^a.j) a.x (mixed a)
    (Cross.found a).next).gates
def tailValue (a : Flow.Data) (w : Nat) :=
  tailSelect (consts a.e) w (a.m.q*a.m.kept.length) (a.m.q*2^a.j) a.x (mixed a)
    (Cross.found a).next
def stopAt (a : Flow.Data) (g : Bits) (r : Bank) (w : Nat) :=
  home (tape (tailG a w) (Cross.after a g)) (valKey (tailValue a w).next)
    (valKey (a.e+1)) (valKey (a.e+2)) (Trial.pack (tailValue a w).value.reverse [])
    (Roster.ticks a.n) (Roster.ticks a.j) r

theorem resetOk (a : Flow.Data) (g : Bits) (r : Bank) :
    Executes cleanup (passed a g r) (stopAt a g r (Bypass.widthB (request a))) := by
  let p := request a
  let w := Bypass.widthB p
  have e : (tailValue a w).next = p.i+13*w :=
    (Bypass.matchesCircuit p).left.symm.trans (Bypass.nextKey p)
  rw [stopAt,e]
  exact cleanOk (tape (tailG a w) (Cross.after a g)) (valKey (p.i+13*w)) (Bypass.keyBus p)
    (valKey (a.e+1)) (valKey (a.e+2)) (Trial.pack (tailValue a w).value.reverse [])
    (Forge.binary p.qt) (Trial.pack p.body []) (Roster.ticks w) (Roster.ticks a.n) (Roster.ticks a.j) r
#print axioms resetOk
end SatReview.Gen.Hist.VM.Rebuild
