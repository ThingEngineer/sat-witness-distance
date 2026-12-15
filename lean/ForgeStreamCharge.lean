import ForgeStreamStage
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def streamClock (q : Chance) (m : Program) :=
  (applyClock (streamStageDevice q m).clock (entryFee q m).clock).clock

theorem streamStageCost {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (v : HistoryState) (sh : shrinking q (instanceAt q g) v)
    (x j z s : Bits) (r : Bank) :
    let d := instanceAt q g
    let t := blockWidthFor q m d
    let h : Head := ⟨x,putCNF g [],z,j⟩
    let w := pack (entry h t s (atStage d v) r)
    fuel (streamStageDevice q m) w ≤
      (streamClock q m).bound (pack (Query.initial h t s blank [] r)).length := by
  have e := entryBound g q m v sh x j z s (blockWidthFor q m (instanceAt q g)) r
  have j0 := entrySmaller (Head.mk x (putCNF g []) z j) (blockWidthFor q m (instanceAt q g)) s (atStage (instanceAt q g) v) r
  have l := monotoneClock (streamStageDevice q m).clock (Nat.le_trans j0 e)
  exact Nat.le_trans l ((applyClock (streamStageDevice q m).clock (entryFee q m).clock).covers _)

def bareClock (q : Chance) (m : Program) :=
  (applyClock streamBuilder.clock (sourceFee q m).clock).clock

theorem barePaid {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (v : HistoryState) (sh : shrinking q (instanceAt q g) v) (r : Bank) :
    let a := atStage (instanceAt q g) v
    fuel streamBuilder (pack (arena (streams a r))) ≤
      (bareClock q m).bound ((putCNF g []).length+(pack r).length) := by
  have e := sourcePaid g q m v sh r (Nat.le_add_right _ (pack r).length) (Nat.le_add_left _ _)
  exact Nat.le_trans (monotoneClock streamBuilder.clock (Nat.le_trans (smaller _ _) e))
    ((applyClock streamBuilder.clock (sourceFee q m).clock).covers _)
#print axioms streamStageCost
#print axioms barePaid
end SatReview.Gen.Hist.VM.Forge
