import ReverseSolver
namespace SatReview.Gen.Hist.VM.Reverse
open Names Iso Aff
theorem rate (q : Chance) {t : Nat} {E : Bits → Prop} (h : Risk q.den t E) :
    AtLeast q.num q.den t E := by
  cases h with
  | intro k v =>
    cases v with
    | intro f a =>
      refine ⟨k,a.left,?_⟩
      have b := Nat.add_le_add_left a.right.right (q.den*k)
      rw [← Nat.mul_add,a.right.left] at b
      have c := Nat.le_trans (Nat.mul_le_mul_right (tapes t) q.belowOne) b
      rw [Nat.succ_mul,Nat.add_comm _ (tapes t),Nat.add_comm (q.den*k)] at c
      exact Hist.plusCancel c

theorem exponential (u : Uniform) (h : RPEqNP) : Exponential ordinary3 := by
  cases strong u h 1 with
  | intro M a =>
    refine ⟨M,?_⟩
    intro n g w y
    have e := a n g w y
    rw [Nat.mul_one] at e
    exact e

theorem randomized (u : Uniform) (q : Chance) (h : RPEqNP) : Randomized ordinary3 q := by
  cases strong u h q.den with
  | intro M a =>
    refine ⟨M,?_⟩
    intro n g w y
    apply rate
    have l : q.den ≤ 2^n*q.den := by
      have r := Nat.mul_le_mul_right q.den (show 1 ≤ 2^n from powPos n)
      rw [Nat.one_mul] at r
      exact r
    exact riskMono l (a n g w y)

theorem core (u : Uniform) : CoreReductions :=
  ⟨fun _ => Cook.deterministic,deterministic u,fun _ => Cook.randomized,randomized u⟩

theorem draft (u : Uniform) : DraftTargets := coreEquivalence.mpr (core u)
theorem original (u : Uniform)
    (p : Eventually ordinary3 twoThirds → Randomized ordinary3 twoThirds) : Question :=
  questionConditional (core u) p (exponential u)
#print axioms rate
#print axioms exponential
#print axioms randomized
#print axioms core
#print axioms draft
#print axioms original
end SatReview.Gen.Hist.VM.Reverse
