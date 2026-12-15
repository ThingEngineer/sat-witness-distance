import FittedFee
namespace SatReview.Gen.Hist.VM.Fitted
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {B : Nat} {p : Rule} {a : Answers} {base d : Input} {g : CNF base.n}
theorem path (l : Legal base g) (u : Fast B p a base) (h : Reach p a base d) :
    ∃ v, d = atStage base v ∧ Legal (atStage base v) g := by
  induction h with
  | init => exact ⟨startStage base,rfl,l⟩
  | next h ask ih =>
    cases ih with
    | intro v z =>
      have j := (u _ h ask).step
      rw [z.left] at j
      let x := atStage base v
      let y := p x (a x)
      exact ⟨(y.fst::v.fst,y.snd),congrArg (advance p a) z.left,nextLegal z.right j⟩
theorem lawful {v : HistoryState} (l : Legal base g) (u : Fast B p a base)
    (h : Reach p a base (atStage base v)) : Legal (atStage base v) g := by
  cases path l u h with
  | intro w z =>
    have e : v = w := congrArg startStage z.left
    rw [e]
    exact z.right
#print axioms path
#print axioms lawful
end SatReview.Gen.Hist.VM.Fitted
