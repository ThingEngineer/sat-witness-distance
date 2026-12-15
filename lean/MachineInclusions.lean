import ReductionClosure
namespace SatReview.Gen.Hist.VM
open Names
variable {L K : Language}

theorem closedP (r : Reduces L K) (h : InP K) : InP L := by
  cases h with
  | intro m a =>
    cases r with
    | intro P u =>
      cases u with
      | intro k v =>
        cases v with
        | intro d w =>
          cases w with
          | intro F z =>
            cases convertP z.left m with
            | intro M e => exact ⟨M,fun x => ((z.right x).trans (a _)).trans (e x).symm⟩

theorem closedRP (r : Reduces L K) (h : InRP K) : InRP L := by
  cases h with
  | intro m a =>
    cases r with
    | intro P u =>
      cases u with
      | intro k v =>
        cases v with
        | intro d w =>
          cases w with
          | intro F z => exact convertRP z.left z.right m a

theorem pInRP (L : Language) (h : InP L) : InRP L := by
  cases h with
  | intro m a =>
    apply compiledRP (deterministicCode m) 3 (runBudget m.clock).clock
    intro x
    refine ⟨0,fun _ => (run m x []).fst,
      (deterministicGuest m x []).weaken ((runBudget m.clock).covers _),?_,?_⟩
    · intro v
      exact ⟨1,Or.inl ⟨(a x).mp v,rfl⟩,by decide⟩
    · intro _ _ v
      exact (a x).mpr v

theorem pInNP (L : Language) (h : InP L) : InNP L := rpInNP L (pInRP L h)

theorem deterministicCharacterization (c : Complete satLanguage) : PEqNP ↔ InP satLanguage :=
  ⟨fun h => (h satLanguage).mpr satInNP,fun h L => ⟨pInNP L,fun l => closedP (c L l) h⟩⟩

theorem randomizedCharacterization (c : Complete satLanguage) : RPEqNP ↔ InRP satLanguage :=
  ⟨fun h => (h satLanguage).mpr satInNP,fun h => rpEqOfContainment (fun L l => closedRP (c L l) h)⟩

theorem randHardWithRuntime {q : Chance} (c : Complete satLanguage)
    (impl : ∀ m, uniqueCorrect m q → RecoveryImplementation q m)
    (h : Randomized (uniqueOn restricted3) q) : RPEqNP :=
  (randomizedCharacterization c).mpr (isolationRuntime h impl)
#print axioms closedP
#print axioms closedRP
#print axioms pInRP
#print axioms pInNP
#print axioms deterministicCharacterization
#print axioms randomizedCharacterization
#print axioms randHardWithRuntime
end SatReview.Gen.Hist.VM
