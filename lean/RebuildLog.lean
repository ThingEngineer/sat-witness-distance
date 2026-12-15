import RebuildOutput
namespace SatReview.Gen.Hist.VM.Rebuild
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def mapLog (p : Constants) (w j : Nat) (m : MapData) (xs : Bus) :
    Logged (Gen.restore p w j m xs) := by
  unfold Gen.restore
  exact seqLog (divideLog _ _ _ _) (fun _ => seqLog (lookupLog _ _ _ _) (fun _ => tailLog _ _ _ _ _ _))

def restored (a : Flow.Data) := Gen.restore (consts a.e) (a.n+1) a.j a.m a.x a.i
def records (a : Flow.Data) := (mapLog (consts a.e) (a.n+1) a.j a.m a.x a.i).gates
def bank (e i n j : Nat) (xs : Bus) (g : Bits) (r : Bank) :=
  home g (valKey i) (valKey (e+1)) (valKey (e+2)) (Trial.pack xs.reverse [])
    (Roster.ticks n) (Roster.ticks j) r
def exitBank (a : Flow.Data) (g : Bits) (r : Bank) :=
  bank a.e (restored a).next a.n a.j (restored a).value (tape (records a) g) r

theorem sameBank (a : Flow.Data) (g : Bits) (r : Bank) :
    exitBank a g r = stopAt a g r (a.n+1) := by
  have e : records a = Divider.traceD (plan a) ++
      ((lookupLog (consts a.e) a.j (divided a).value.snd a.m.kept (divided a).next).gates ++
        tailG a (a.n+1)) := by
    unfold records mapLog Gen.restore seqLog appendTrace
    dsimp only
    unfold tailG mixed Splice.body Cross.found divided Divider.resultD Divider.traceD plan Divider.widthD
    rfl
  rw [exitBank,e,tapeJoin,tapeJoin]
  rfl

theorem emitted (a : Flow.Data) : Emit.expand (records a) = (restored a).rows :=
  (mapLog (consts a.e) (a.n+1) a.j a.m a.x a.i).agrees
#print axioms sameBank
#print axioms emitted
end SatReview.Gen.Hist.VM.Rebuild
