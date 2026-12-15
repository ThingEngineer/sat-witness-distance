import QueryMonotone
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
open Iso.Budget
def packetFee (q : Chance) (m : Program) :=
  let upper := clockBudget (getScale (params q m)).size.clock
  (fixed packetFactor).mul (upper.power 28)
def localFee (q : Chance) (m : Program) :=
  stageFee (config q m) (packetFee q m) Budget.size (clockBudget (getAllot (params q m)).size.clock)

variable {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program) (v : HistoryState)

theorem localBound (sh : shrinking q (instanceAt q g) v) (b : Bits)
    (l : b.length ≤ blockWidthFor q m (instanceAt q g)) :
    let d := atStage (instanceAt q g) v
    stageTime (config q m) (restrictedPacket d).length (n+1) b.length ≤
      (localFee q m).clock.bound (putCNF g []).length := by
  let y := putCNF g []
  have a := (getScale (params q m)).size.pays (putCNF g [])
  have t := (getAllot (params q m)).size.pays (putCNF g [])
  rw [scaleExact] at a
  rw [allotExact] at t
  have u := Walsh.liftBoundAt (votePacket (fitsScale _ _) sh) a
  have s := Nat.le_trans (Nat.le_succ _) u
  have w : n+1 ≤ y.length := declaredBound g []
  exact Nat.le_trans (stageOrder (config q m) s w (Nat.le_trans l t))
    ((localFee q m).covers y.length)
#print axioms localBound
end SatReview.Gen.Hist.VM.Query
