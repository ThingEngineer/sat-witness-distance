import SoloOracle
namespace SatReview.Gen.Hist.VM.Solo
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {α : Exponent} {n : Nat} (P : Fitted.Plan α) (m : Program) (g : CNF n)
def writer : Piece := ⟨Fitted.code P,Fitted.charge P⟩
def machine := Flow.join (writer P) (call m)
def result (v : HistoryState) (r : Bank) :=
  let d := Fitted.stage P g v
  Query.output [] (recordOne m d) (Broad.tail d (putCNF g []::r))
variable {v : HistoryState}
theorem stage (w : Width g) (h : Fitted.reached P g (classAnswer m) v)
    (ask : threshold (Fitted.base P g) ≤ v.snd) (r : Bank) :
    Active.RunsOn (machine P m) (arena (Fitted.input P g v r)) (result P m g v r) := by
  have j : Active.RunsOn (writer P) (arena (Fitted.input P g v r)) (Fitted.endBank P g v r) :=
    Fitted.machine P g w h ask r
  exact Active.chain j (runCall m (Fitted.stage P g v) _)
theorem exact (w : Width g) (h : Fitted.reached P g (classAnswer m) v)
    (ask : threshold (Fitted.base P g) ≤ v.snd) (r : Bank) (coins : Bits) :
    run (Flow.program (machine P m)) (VM.pack (arena (Fitted.input P g v r))) coins =
      (true,VM.pack (result P m g v r)) :=
  timedDeviceRun (stage P m g w h ask r) (machine P m).clock (Nat.le_refl _) coins
#print axioms stage
#print axioms exact
end SatReview.Gen.Hist.VM.Solo
