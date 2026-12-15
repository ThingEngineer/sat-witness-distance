import EmitSize
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
def docked (h : Head) (t : Nat) (s : Bits) (x : Input) (r : Bank) :=
  context h t s ++ loaded x r
def stageCode (q : Chance) (m : Program) := connect (rebase 11 mainCode.code) (streamStageCode q m)
def stageBill (q : Chance) (m : Program) := combined (streamStageFee q m).clock
def stageDevice (q : Chance) (m : Program) := timedDevice (stageCode q m) (stageBill q m).clock

theorem dockedRun (h : Head) (t : Nat) (s : Bits) (x : Input) (r : Bank) :
    let w := docked h t s x r
    Runs (rebase 11 mainCode.code) w (linear.bound (pack w).length) (entry h t s x r) := by
  have u := runSafe (context h t s) (compiled x r)
  exact u.grow (monotoneClock linear (packedTail (context h t s) (loaded x r)))

theorem gateStageRun {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (v : HistoryState) (sh : shrinking q (instanceAt q g) v)
    (x j z s : Bits) (r : Bank) :
    let base := instanceAt q g
    let t := blockWidthFor q m base
    let h : Head := ⟨x,putCNF g [],z,j⟩
    let w := docked h t s (atStage base v) r
    Runs (stageCode q m) w ((stageBill q m).clock.bound (pack w).length)
      (dock (replace h (z.drop t)) t s (Query.answer q m base v (z.take t) (spare r))) := by
  let h : Head := ⟨x,putCNF g [],z,j⟩
  let d := instanceAt q g
  let t := blockWidthFor q m d
  let a := atStage d v
  let u := dockedRun h t s a r
  have p := streamStageRun g q m v sh x j z s r
  have e := monotoneClock (streamStageFee q m).clock (outputSpace (c:=linear) u)
  exact (u.thenRun (p.grow e)).grow ((stageBill q m).covers _)

theorem gateStageExact {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (v : HistoryState) (sh : shrinking q (instanceAt q g) v)
    (x j z s : Bits) (r : Bank) (coins : Bits) :
    let base := instanceAt q g
    let t := blockWidthFor q m base
    let h : Head := ⟨x,putCNF g [],z,j⟩
    let w := docked h t s (atStage base v) r
    run (stageDevice q m) (pack w) coins =
      (true,pack (dock (replace h (z.drop t)) t s (Query.answer q m base v (z.take t) (spare r)))) :=
  timedDeviceRun (gateStageRun g q m v sh x j z s r) (stageBill q m).clock (Nat.le_refl _) coins
#print axioms dockedRun
#print axioms gateStageRun
#print axioms gateStageExact
end SatReview.Gen.Hist.VM.Emit
