import QueryPayload
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
theorem delta (h : Head) (t : Nat) (s : Bits) (a : RowsIn) (b : Bits) (r : Bank) :
    (pack (initial h t s a b r)).length =
      (pack (initial h t s blank b r)).length + 2*rowMass a := by
  unfold initial slot regs inputs
  apply framePad
  apply framePad
  apply framePad
  apply framePad
  apply framePad
  apply framePad
  apply framePad
  apply framePad
  apply framePad
  apply framePad
  apply framePad
  exact payload a r

def room (q : Chance) (m : Program) :=
  Budget.size.add ((Budget.fixed 2).mul (clockBudget (footprintFee (packetFee q m)).clock))

theorem roomBound {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (v : HistoryState) (sh : shrinking q (instanceAt q g) v)
    (x j z s b : Bits) (t : Nat) (r : Bank) :
    let d := instanceAt q g
    let h : Head := ⟨x,putCNF g [],z,j⟩
    (pack (initial h t s (compact (atStage d v)) b r)).length ≤
      (room q m).clock.bound (pack (initial h t s blank b r)).length := by
  let h : Head := ⟨x,putCNF g [],z,j⟩
  have a := materializedBound g q m v sh
  rw [efficientExact] at a
  have p := inputBound h t s blank b r
  have e := Nat.le_trans a (monotoneClock (footprintFee (packetFee q m)).clock p)
  dsimp only
  rw [delta]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 e) _) ((room q m).covers _)
#print axioms delta
#print axioms roomBound
end SatReview.Gen.Hist.VM.Query
