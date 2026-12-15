import TrialSelect
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
namespace Job
variable (a : Job)
def pick : Pick := ⟨a.z,a.circuit.next,a.circuit.value.snd,a.circuit.value.fst,a.xs⟩
theorem pickWidth : a.pick.w = a.w := plusLength a.z a.xs a.rhs a.sub a.w a.i
theorem endKey : a.pick.keyAt a.pick.w = a.i + 8*a.w := by
  rw [pickWidth]
  show a.circuit.next + 3*a.w = _
  rw [indexEq,keyAt,Nat.add_assoc,← Rank.addProduct]

theorem pickRoom {d : Nat} (h : a.Room d) (k : K (a.i + 8*a.w) ≤ d) :
    a.pick.Room d := by
  have b := h.result (Nat.le_refl _)
  have c : Fits d a.circuit.value.snd := by
    cases h.carry (Nat.le_refl _) with
    | intro n u =>
      rw [wireEq,u.left]
      exact plainFits u.right
  have f : Ready d a.circuit.value.fst := by
    rw [wordEq]
    exact readyRev b.left
  rw [← a.endKey] at k
  exact ⟨c,a.pickWidth.symm,h.inputs,k,f,Nat.le_trans (Nat.le_of_eq a.pickWidth) h.width⟩
end Job
#print axioms Job.pickWidth
#print axioms Job.endKey
#print axioms Job.pickRoom
end SatReview.Gen.Hist.VM.Trial
