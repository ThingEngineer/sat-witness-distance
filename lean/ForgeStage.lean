import ForgeDock
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def onlineCode (q : Chance) (m : Program) := connect dockCode (oneCode q m)
def onlineFee (q : Chance) (m : Program) :=
  together (clockBudget setupClock) (clockBudget (oneFee q m).clock)
def onlineDevice (q : Chance) (m : Program) :=
  timedDevice (onlineCode q m) (onlineFee q m).clock

theorem onlineRun {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (v : HistoryState) (sh : shrinking q (instanceAt q g) v)
    (x j z s : Bits) (r : Bank) :
    let base := instanceAt q g
    let t := blockWidthFor q m base
    let h : Head := ⟨x,putCNF g [],z,j⟩
    let w := incoming h t s (atStage base v) r
    Runs (onlineCode q m) w ((onlineFee q m).clock.bound (pack w).length)
      (dock (replace h (z.drop t)) t s (Query.answer q m base v (z.take t) (spare r))) := by
  let h : Head := ⟨x,putCNF g [],z,j⟩
  let d := instanceAt q g
  let t := blockWidthFor q m d
  let a := atStage d v
  let w := incoming h t s a r
  have u := atScheduler h t s a r
  have p := oneRun g q m v sh x j z s (spare r)
  have e := monotoneClock (oneFee q m).clock (sourceBound h t s a r)
  exact (u.thenRun (p.grow e)).grow ((onlineFee q m).covers (pack w).length)

theorem onlineExact {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (v : HistoryState) (sh : shrinking q (instanceAt q g) v)
    (x j z s : Bits) (r : Bank) (coins : Bits) :
    let base := instanceAt q g
    let t := blockWidthFor q m base
    let h : Head := ⟨x,putCNF g [],z,j⟩
    let w := incoming h t s (atStage base v) r
    run (onlineDevice q m) (pack w) coins =
      (true,pack (dock (replace h (z.drop t)) t s (Query.answer q m base v (z.take t) (spare r)))) :=
  timedDeviceRun (onlineRun g q m v sh x j z s r) (onlineFee q m).clock (Nat.le_refl _) coins
#print axioms onlineRun
#print axioms onlineExact
end SatReview.Gen.Hist.VM.Forge
