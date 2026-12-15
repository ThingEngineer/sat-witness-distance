import ForgeEnvelope
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def positionFee (q : Chance) (m : Program) :=
  (Budget.fixed 2396).mul ((clockBudget (getScale (params q m)).size.clock).power 14)

theorem sourcePositions {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (v : HistoryState) (sh : shrinking q (instanceAt q g) v) :
    (owners (atStage (instanceAt q g) v)).length ≤
      (positionFee q m).clock.bound (putCNF g []).length := by
  have a := (getScale (params q m)).size.pays (putCNF g [])
  rw [scaleExact] at a
  exact Nat.le_trans (Walsh.liftBoundAt (scaleVote (fitsScale _ _) sh) a)
    ((positionFee q m).covers _)

def sourceFee (q : Chance) (m : Program) :=
  inputFee (clockBudget (positionFee q m).clock) Budget.size

theorem sourcePaid {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (v : HistoryState) (sh : shrinking q (instanceAt q g) v)
    (r : Bank) {s : Nat} (l : (putCNF g []).length ≤ s) (e : (pack r).length ≤ s) :
    (pack (arena (dataFor (atStage (instanceAt q g) v) r))).length ≤
      (sourceFee q m).clock.bound s := by
  have h := Nat.le_trans (sourcePositions g q m v sh) (monotoneClock _ l)
  exact Nat.le_trans (fitsInput _ _ h e) ((sourceFee q m).covers s)
#print axioms sourcePositions
#print axioms sourcePaid
end SatReview.Gen.Hist.VM.Forge
