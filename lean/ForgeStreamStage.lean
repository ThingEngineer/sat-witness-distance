import ForgeStreamDock
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def streamStageCode (q : Chance) (m : Program) := connect streamDock (oneCode q m)
def streamStageFee (q : Chance) (m : Program) :=
  together (clockBudget streamSetup) (clockBudget (oneFee q m).clock)
def streamStageDevice (q : Chance) (m : Program) :=
  timedDevice (streamStageCode q m) (streamStageFee q m).clock

theorem streamStageRun {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (v : HistoryState) (sh : shrinking q (instanceAt q g) v)
    (x j z s : Bits) (r : Bank) :
    let base := instanceAt q g
    let t := blockWidthFor q m base
    let h : Head := ⟨x,putCNF g [],z,j⟩
    let w := entry h t s (atStage base v) r
    Runs (streamStageCode q m) w ((streamStageFee q m).clock.bound (pack w).length)
      (dock (replace h (z.drop t)) t s (Query.answer q m base v (z.take t) (spare r))) := by
  let h : Head := ⟨x,putCNF g [],z,j⟩
  let d := instanceAt q g
  let t := blockWidthFor q m d
  let a := atStage d v
  let w := entry h t s a r
  have u := streamDockOk h t s a r
  have p := oneRun g q m v sh x j z s (spare r)
  have e := monotoneClock (oneFee q m).clock (entrySource h t s a r)
  exact (u.thenRun (p.grow e)).grow ((streamStageFee q m).covers (pack w).length)

theorem streamStageExact {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (v : HistoryState) (sh : shrinking q (instanceAt q g) v)
    (x j z s : Bits) (r : Bank) (coins : Bits) :
    let base := instanceAt q g
    let t := blockWidthFor q m base
    let h : Head := ⟨x,putCNF g [],z,j⟩
    let w := entry h t s (atStage base v) r
    run (streamStageDevice q m) (pack w) coins =
      (true,pack (dock (replace h (z.drop t)) t s (Query.answer q m base v (z.take t) (spare r)))) :=
  timedDeviceRun (streamStageRun g q m v sh x j z s r) (streamStageFee q m).clock (Nat.le_refl _) coins
#print axioms streamStageRun
#print axioms streamStageExact
end SatReview.Gen.Hist.VM.Forge
