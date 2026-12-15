import EventualCorollary
namespace SatReview.Gen.Hist.VM.Eventual
open Names Iso Aff
def triples : Domain := fun _ g => ∀ c, c ∈ g → Triple c
def exactly : Domain := fun _ g => ∀ c, c ∈ g → c.length = 3
theorem inclusion : ∀ n g, triples n g → exactly n g := by
  intro n g h c e
  cases h c e with
  | intro i a =>
    cases a with
    | intro j b =>
      cases b with
      | intro k w => rw [w.left]; rfl
def conclusions (D : Domain) :=
  Cuts.Det D ∧ Cuts.Rand D ∧ (High D ↔ RPEqNP) ∧ (High (uniqueOn D) ↔ RPEqNP)
theorem conventions : conclusions exactly ∧ conclusions triples ∧ conclusions restricted3 := by
  have a : ∀ n g, restricted3 n g → triples n g := fun _ _ h => h.triples
  have b : Inside exactly := fun _ _ h c e => Nat.le_of_eq (h c e)
  exact ⟨sandwich (fun n g v => inclusion n g (a n g v)) b,
    sandwich a (fun n g v => b n g (inclusion n g v)),
    sandwich (fun _ _ v => v) (fun _ g => classWidth g)⟩
#print axioms inclusion
#print axioms conventions
end SatReview.Gen.Hist.VM.Eventual
