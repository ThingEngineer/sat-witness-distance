import RetainStage
namespace SatReview.Gen.Hist.VM.Retain
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {α : Exponent} {n : Nat} (P : Fitted.Plan α) (m : Program) (g : CNF n) (v : HistoryState)
def next := startStage (advance (Fitted.policy P g) (classAnswer m) (Fitted.stage P g v))
def active := threshold (Fitted.base P g) ≤ v.snd
def kept := gather (Prune.decision P m g v) 0 (2^(Fitted.base P g).r)
theorem exactNext :
    Revise.after v (Fitted.base P g).r (kept P m g v) = next P m g v := rfl
theorem alive (w : Width g) (h : Fitted.reached P g (classAnswer m) v) (u : active P g v) :
    0 < (kept P m g v).length :=
  (Fitted.fast P g w (classAnswer m) (Fitted.stage P g v) h u).step.left.pos
theorem nextReach (h : Fitted.reached P g (classAnswer m) v) (u : active P g v) :
    Fitted.reached P g (classAnswer m) (next P m g v) :=
  Reach.next (p:=Fitted.policy P g) (a:=classAnswer m) (base:=Fitted.base P g) (d:=Fitted.stage P g v) h u
theorem transition (w : Width g) (h : Fitted.reached P g (classAnswer m) v)
    (u : active P g v) (r : Bank) :
    Executes stage (Revise.entry (Prune.tape P m g v) v r) (Revise.output (next P m g v) r) := by
  rw [← exactNext]
  exact runStage (Prune.ruleOk P m g v) (alive P m g v w h u) v r (Nat.le_trans (Nat.le_add_right _ _) u)
#print axioms exactNext
#print axioms alive
#print axioms nextReach
#print axioms transition
end SatReview.Gen.Hist.VM.Retain
