import SeriesPayment
namespace SatReview.Gen.Hist.VM.Series
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {n L s : Nat} {a : JobH} {g : Bits} {f : CNF n} {r : Bank}
def progress (a : JobH) (g f : Bits) (k : Nat) (r : Bank) :=
  state a g f k ++ (encoded a k::r)

theorem afterState (a : JobH) (g f : Bits) (k : Nat) (r : Bank) :
    progress a g f (k+1) r =
      Rebuild.exitBank (item a k) (traceH a g k) (f::encoded a (k+1)::r) := by
  have e : (part a (k+1)).value = (Rebuild.restored (item a k)).value :=
    congrArg Flow.Data.x (sucData a k)
  have i : (part a (k+1)).next = (Rebuild.restored (item a k)).next :=
    congrArg Flow.Data.i (sucData a k)
  rw [progress,state,e,i,nextTrace]
  rfl

theorem oneStep (h : Valid a g f L) (b : Cover a g (putCNF f []) r s)
    {k : Nat} (l : k < a.maps.length) :
    Forge.Walk (space s) 29 (unit L) 1 (progress a g (putCNF f []) k r)
      (progress a g (putCNF f []) (k+1) r) := by
  let y := putCNF f []
  let t := encoded a (k+1)
  let x := item a k
  have cert := Unroll.stageOk (invariant h k) t r
  have step : Good (space s) (unit L) (Unroll.raw x (traceH a g k) y t r)
      (Rebuild.exitBank x (traceH a g k) (y::t::r)) :=
    ⟨Runs.grow cert (monotoneClock (Unroll.stage L).clock (paid h b l))⟩
  rw [afterState,progress,streamStep a l]
  exact once (state a g y k) (putMap x.m t) r step
#print axioms afterState
#print axioms oneStep
end SatReview.Gen.Hist.VM.Series
