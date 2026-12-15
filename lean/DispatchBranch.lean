import DispatchBudget
namespace SatReview.Gen.Hist.VM.Dispatch
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def listing {f : Bits → Nat} (a : Calc f) (m : Program) :=
  connect (request a m).code Dispatch.finish
theorem branch (p : Schedule.Params) (m : Program) (c : Clock) (L : Nat) :
    BranchRuns c L true (listing (portion p) m) 0
      (Dispatch.price c (request (portion p) m)).clock (Enclose.generic p m) := by
  constructor
  · intro x j y _
    exact Enclose.shrink p m x j y
  · intro x j y b _ l u v
    let h : Head := ⟨x,y,b,tally j⟩
    let a := request (portion p) m
    let t := Schedule.total p y
    let k := (VM.pack (Selector.start h [])).length
    let f := Flow.joinFee a.clock fee.clock
    have s := requestOk (portion p) m h
    have z := reply x (b.drop t) (Enclose.response m y (b.take t)) j
    have r := z.weaken (monotoneClock fee.clock (outputSpace (c:=a.clock) s))
    have g := (Selector.follow s r).weaken (f.covers k)
    exact g.weaken (Nat.le_trans (monotoneClock f.clock (source l u v))
      ((Dispatch.price c a).covers x.length))
#print axioms branch
end SatReview.Gen.Hist.VM.Dispatch
