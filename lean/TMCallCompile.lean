import TMCallJudge
namespace SatReview.Gen.Hist.VM.TMCall
open Names Iso Aff Selector Schedule Query Forge TapeTM
def plainProgram (m : TapeTM.Machine) := VM.machine (normal m) 5 (normalPrice m.clock).clock
theorem eqAccept (m : TapeTM.Machine) (x : Bits) :
    accepts (plainProgram m) x [] ↔ acceptsTM m x [] := by
  have e := deterministicRun (normalPrice m.clock).clock (Nat.le_refl _) (normalRun m x) []
  unfold accepts plainProgram acceptsTM
  rw [e]
  exact Iff.rfl

def randomCode (m : TapeTM.Machine) := OutputLaw.listing m.clock (judge m.table)
def randomPrice (c : Clock) := OutputLaw.cost c (bill c).clock
theorem randomRun (m : TapeTM.Machine) (x : Bits) :
    Solves (randomCode m) (initial 5 x) ((randomPrice m.clock).clock.bound x.length)
      (m.clock.bound x.length) (fun b => (TapeTM.result m x b).fst) := by
  have h := placedParts (placed (randomCode m))
  have v := h.right
  rw [Nat.zero_add] at v
  have z := placedParts v
  apply Solves.weaken _ ((randomPrice m.clock).covers _)
  apply Solves.lead (counterRun m.clock h.left x [[],[]])
  apply sampleRun (p:=(VM.counter m.clock).length) z.left x [] (m.clock.bound x.length)
    [[],[],[]] ((bill m.clock).clock.bound x.length)
  intro b e
  exact shiftSolves (p:=(VM.counter m.clock).length+7) z.right (TMCall.decide m x b e)
#print axioms eqAccept
#print axioms randomRun
end SatReview.Gen.Hist.VM.TMCall
