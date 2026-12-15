import EncloseAnswers
namespace SatReview.Gen.Hist.VM.Dispatch
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def portion (p : Schedule.Params) : Calc (Schedule.total p) :=
  (getRounds p).mul (getAllot p)
def cutFee {f : Bits → Nat} (a : Calc f) :=
  (clockBudget prepareFee.clock).add ((clockBudget a.cost.clock).add (clockBudget (splitFee a.size).clock))
def cut {f : Bits → Nat} (a : Calc f) : Piece :=
  ⟨connect Schedule.prepare (connect a.listing Schedule.splitCode),(cutFee a).clock⟩
def divided (h : Head) (t : Nat) :=
  slot (Schedule.replace h (h.tape.drop t)) (tally t) (h.tape.take t) [] (Schedule.inputs h.y [])
theorem cutOk {f : Bits → Nat} (a : Calc f) (h : Head) :
    Active.RunsOn (cut a) (Selector.start h []) (divided h (f h.y)) := by
  have l : h.y.length ≤ (VM.pack (Selector.start h [])).length :=
    Bypass.component (.tail _ (.head _))
  have s := (Schedule.splitRun h [] (Schedule.inputs h.y []) (f h.y)).grow
    ((splitFee a.size).pays h.y)
  have t := (a.run h [] []).grow (a.cost.pays h.y)
  exact ((prepareRun h []).thenRun (t.thenRun s)).grow
    (Nat.le_trans ((cutFee a).covers _) (monotoneClock _ l))
#print axioms cutOk
end SatReview.Gen.Hist.VM.Dispatch
