import QueryDevice
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
def oneCode (q : Chance) (m : Program) := connect splitCode (compactCode q m)
def oneFee (q : Chance) (m : Program) :=
  (clockBudget (splitFee (getAllot (params q m)).size).clock).add (clockBudget (compactFee q m).clock)
def oneDevice (q : Chance) (m : Program) := device (oneCode q m) (oneFee q m).clock

theorem oneRun {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (v : HistoryState) (sh : shrinking q (instanceAt q g) v)
    (x j z s : Bits) (r : Bank) :
    let d := instanceAt q g
    let t := blockWidthFor q m d
    let h : Head := ⟨x,putCNF g [],z,j⟩
    let w := initial h t s (compact (atStage d v)) [] r
    Runs (oneCode q m) w ((oneFee q m).clock.bound h.y.length)
      (dock (replace h (z.drop t)) t s (answer q m d v (z.take t) r)) := by
  let h : Head := ⟨x,putCNF g [],z,j⟩
  let d := instanceAt q g
  let t := blockWidthFor q m d
  have e : (counts h.y).fst = d.n := congrArg Prod.fst (countExact g)
  have u := compactRun q m d v (replace h (z.drop t)) t s (z.take t) r e
  have a := splitRun h s (inputs h.y (waiting (compact (atStage d v)) [] r)) t
  have k := (splitFee (getAllot (params q m)).size).pays (putCNF g [])
  rw [allotExact] at k
  have l := compactBound g q m v sh (z.take t) (takeAtMost _ _)
  exact (a.thenRun u).grow (Nat.le_trans (Nat.add_le_add k l) ((oneFee q m).covers _))
#print axioms oneRun
end SatReview.Gen.Hist.VM.Query
