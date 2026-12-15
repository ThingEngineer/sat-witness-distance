import EncloseInvoke
namespace SatReview.Gen.Hist.VM.Enclose
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def decode (z : Bits) : Bits → Reply
  | true::w => .hit w
  | _ => .miss z
def generic (p : Schedule.Params) (P : Program) : RecoveryFn := fun _ _ y b =>
  let t := Schedule.total p y
  decode (b.drop t) (response P y (b.take t))
def answer (q : Chance) (m : Program) := generic (Schedule.params q m) (machine q m)
theorem shrink (p : Schedule.Params) (P : Program) (x : Bits) (j : Nat) (y : Bits) :
    shrinkingTape (generic p P x j y) := by
  intro b z e
  let t := Schedule.total p y
  have a (v : Bits) (h : decode (b.drop t) v = .miss z) : z.length ≤ b.length := by
    cases v with
    | nil => cases h; exact dropAtMost _ _
    | cons d w =>
      cases d with
      | false => cases h; exact dropAtMost _ _
      | true => cases h
  exact a (response P y (b.take t)) e
theorem faithful (q : Chance) (m : Program) : VotingAnswers q m (answer q m) := by
  intro x j _ n g w _ l b e z
  have t := clocked g q m w l b e [] []
  rw [Knowledge.empty] at t
  dsimp only at t
  unfold answer generic
  dsimp only
  rw [totalExact,← e,(cutCat b z).left,(cutCat b z).right,response,t]
  cases votedWitness q m (instanceAt q g) g b <;> rfl
#print axioms shrink
#print axioms faithful
end SatReview.Gen.Hist.VM.Enclose
