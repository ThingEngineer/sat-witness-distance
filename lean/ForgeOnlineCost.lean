import ForgeContextSize
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def integratedClock (q : Chance) (m : Program) :=
  (applyClock (onlineDevice q m).clock (entryFee q m).clock).clock

theorem onlineCost {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (v : HistoryState) (sh : shrinking q (instanceAt q g) v)
    (x j z s : Bits) (r : Bank) :
    let d := instanceAt q g
    let t := blockWidthFor q m d
    let h : Head := ⟨x,putCNF g [],z,j⟩
    let w := pack (incoming h t s (atStage d v) r)
    fuel (onlineDevice q m) w ≤
      (integratedClock q m).bound (pack (Query.initial h t s blank [] r)).length := by
  have e := entryBound g q m v sh x j z s (blockWidthFor q m (instanceAt q g)) r
  have l := monotoneClock (onlineDevice q m).clock e
  exact Nat.le_trans l ((applyClock (onlineDevice q m).clock (entryFee q m).clock).covers _)

def builderClock (q : Chance) (m : Program) :=
  (applyClock builder.clock (sourceFee q m).clock).clock

theorem builderCost {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (v : HistoryState) (sh : shrinking q (instanceAt q g) v) (r : Bank) :
    let a := atStage (instanceAt q g) v
    fuel builder (pack (arena (dataFor a r))) ≤
      (builderClock q m).bound ((putCNF g []).length+(pack r).length) := by
  have e := sourcePaid g q m v sh r (Nat.le_add_right _ (pack r).length) (Nat.le_add_left _ _)
  exact Nat.le_trans (monotoneClock builder.clock e)
    ((applyClock builder.clock (sourceFee q m).clock).covers _)
#print axioms onlineCost
#print axioms builderCost
end SatReview.Gen.Hist.VM.Forge
