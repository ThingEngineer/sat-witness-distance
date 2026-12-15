import QuerySize
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
def applyClock (d c : Clock) : Budget (fun i => d.bound (c.bound i)) :=
  (Budget.fixed d.factor).mul (((clockBudget c).add (Budget.fixed 1)).power d.power)

def frontClock (q : Chance) (m : Program) :=
  (applyClock (oneDevice q m).clock (room q m).clock).clock

theorem standard {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (v : HistoryState) (sh : shrinking q (instanceAt q g) v)
    (x j z s : Bits) (r : Bank) (coins : Bits) :
    let d := instanceAt q g
    let t := blockWidthFor q m d
    let h : Head := ⟨x,putCNF g [],z,j⟩
    let w := pack (initial h t s (compact (atStage d v)) [] r)
    fuel (oneDevice q m) w ≤ (frontClock q m).bound (pack (initial h t s blank [] r)).length ∧
    run (oneDevice q m) w coins =
      (true,pack (dock (replace h (z.drop t)) t s (answer q m d v (z.take t) r))) := by
  let h : Head := ⟨x,putCNF g [],z,j⟩
  let d := instanceAt q g
  let t := blockWidthFor q m d
  have c := roomBound g q m v sh x j z s [] t r
  have a := monotoneClock (oneDevice q m).clock c
  have e := inputBound h t s (compact (atStage d v)) [] r
  exact ⟨Nat.le_trans a ((applyClock (oneDevice q m).clock (room q m).clock).covers _),
    deviceRun (oneRun g q m v sh x j z s r) (oneFee q m).clock (monotoneClock _ e) coins⟩
#print axioms standard
end SatReview.Gen.Hist.VM.Query
