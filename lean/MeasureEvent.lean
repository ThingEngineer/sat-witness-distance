import MeasureSame
namespace SatReview.Gen.Hist.VM.Measure
open Names Iso Aff OutputLaw
variable {t n i j : Nat} {f g : Response} {E : Bits → Prop}
theorem lower (a : Same t f n g) (d : ∀ y, E y ∨ ¬ E y)
    (h : Tally t (fun b => E (f b)) i) (l : Tally n (fun b => E (g b)) j) :
    tapes n*i ≤ tapes t*j := by
  cases Patch.detector E d t f with
  | intro p w =>
    have z := tallyTransport t (fun b => E (f b)) (fun b => p (f b) = true)
      (fun b e => ⟨w.right b e,w.left _⟩) i h
    have eq : i = score t p f := tallyUnique _ _ _ _ z (tallyBits (fun b => p (f b)) t)
    rw [eq,← a p]
    exact Nat.mul_le_mul_left _ (Reverse.countLower l (fun b => p (g b)) (fun _ => w.left _))

theorem transfer (a : Same t f n g) (d : ∀ y, E y ∨ ¬ E y)
    (h : Tally t (fun b => E (f b)) i) :
    ∃ j, Tally n (fun b => E (g b)) j ∧ tapes t*j = tapes n*i := by
  cases tallyExists n (fun b => E (g b)) (fun _ => d _) with
  | intro j l =>
    exact ⟨j,l,Nat.le_antisymm (Measure.lower (fun p => (a p).symm) d l h)
      (Measure.lower a d h l)⟩

theorem real (a : Same t f n g) (d : ∀ y, E y ∨ ¬ E y) {x : Cuts.Positive}
    (h : Cuts.meets x t (fun b => E (f b))) : Cuts.meets x n (fun b => E (g b)) := by
  cases h with
  | intro i w =>
    cases Measure.transfer a d w.left with
    | intro j p =>
      refine ⟨j,p.left,?_⟩
      intro v
      apply w.right
      apply x.down _ v
      unfold Cuts.le Cuts.probability
      dsimp only
      rw [Nat.mul_comm i,Nat.mul_comm j,p.right]
      exact Nat.le_refl _
#print axioms lower
#print axioms transfer
#print axioms real
end SatReview.Gen.Hist.VM.Measure
