import CutsChance
namespace SatReview.Gen.Hist.VM.Cuts
open Names Iso Aff
theorem belowChance {x : Positive} (a : x.lower half) (b : below x one) :
    ∃ q : Chance, ∀ D, success D x → Randomized D q := by
  cases x.rounded a with
  | intro r l =>
    cases b with
    | intro s e =>
      have u := thenLt (x:=r) (y:=s) (Nat.le_of_lt (separate l.right e.left)) e.right
      refine ⟨⟨r.num,r.den,(openRight r).mp l.left,(underOne r).mp u⟩,?_⟩
      intro D h
      cases h with
      | intro m w =>
        refine ⟨m,?_⟩
        intro n g y v
        cases w n g y v with
        | intro k p =>
          have z := separate l.right p.right
          unfold lt probability at z
          dsimp only at z
          rw [Nat.mul_comm k] at z
          exact ⟨k,p.left,Nat.le_of_lt z⟩

def Rand (D : Domain) :=
  ∀ x : Positive, x.lower half → below x one →
    (success D x ↔ RPEqNP) ∧ (success (uniqueOn D) x ↔ RPEqNP)
theorem extendRand {D : Domain} (h : RandomizedTarget D) : Rand D := by
  intro x a b
  cases above a b with
  | intro p f =>
    cases belowChance a b with
    | intro q g =>
      exact ⟨⟨fun v => (h q).left.mp (g D v),fun v => f D ((h p).left.mpr v)⟩,
        ⟨fun v => (h q).right.mp (g _ v),fun v => f _ ((h p).right.mpr v)⟩⟩

def Manuscript := Det ordinary3 ∧ Det restricted3 ∧ Rand ordinary3 ∧ Rand restricted3

theorem deterministic : Det ordinary3 ∧ Det restricted3 :=
  ⟨extendDet Intake.deterministic.left,extendDet Intake.deterministic.right⟩
theorem randomized : Rand ordinary3 ∧ Rand restricted3 :=
  ⟨extendRand Intake.randomized.left,extendRand Intake.randomized.right⟩
theorem combined : Manuscript ∧ Question :=
  ⟨⟨deterministic.left,deterministic.right,randomized⟩,Patch.original⟩
#print axioms belowChance
#print axioms extendRand
#print axioms deterministic
#print axioms randomized
#print axioms combined
end SatReview.Gen.Hist.VM.Cuts
