import FittedPlan
namespace SatReview.Gen.Hist.VM.Fitted
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {α : Exponent} {n : Nat} (P : Plan α) (g : CNF n)
def stage (v : HistoryState) := atStage (base P g) v
def reached (a : Answers) (v : HistoryState) :=
  Reach (policy P g) a (base P g) (stage P g v)
def toll := (fee P.s P.L).clock
theorem pos : 0 < fuel P g := powerPositive (powerPositive (powPos _) _) _
theorem fast (w : Width g) (a : Answers) : Fast (fuel P g) (policy P g) a (base P g) :=
  fastWithin (legal P g w) rfl (pos P g) (pace P g a)
variable {a : Answers} {v : HistoryState}
theorem stageLegal (w : Width g) (h : reached P g a v) :
    Legal (stage P g v) (source P g) :=
  lawful (legal P g w) (fast P g w a) h
theorem small (w : Width g) (h : reached P g a v) :
    v.fst.length < Hist.cap (fuel P g) (base P g) :=
  withinCap (legal P g w) rfl (pos P g) (pace P g a) h
theorem keys (w : Width g) (h : reached P g a v) (ask : threshold (base P g) ≤ v.snd)
    {m : Nat} (u : (putCNF g []).length ≤ m) :
    (ownerBits (owners (stage P g v))).length ≤ (toll P).bound m :=
  paid P.large u _ (sized P g a _ h (small P g w h) ask)
theorem rankSize (v : HistoryState) :
    (stage P g v).r = (TwinAxis.width P.b (height P g) + TwinAxis.width P.b (height P g))+1 :=
  Nat.add_comm 1 _
#print axioms pos
#print axioms fast
#print axioms stageLegal
#print axioms small
#print axioms keys
#print axioms rankSize
end SatReview.Gen.Hist.VM.Fitted
