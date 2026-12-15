import AllTrials
namespace SatReview.Gen.Hist.VM
open Names
open Iso
def SingleTrial (q : Chance) (m : Program) :=
  ∃ T k d F, TrialRuns (tapeClock q m) T k d F ∧ faithfulTrials q m F

theorem fullWorker {q : Chance} {m : Program} {T : Listing} {k : Nat} {d : Clock} {F : TrialFn}
    (a : TrialRuns (tapeClock q m) T k d F) (h : faithfulTrials q m F) :
    Implements q m (worker T) k (workBudget (tapeClock q m) d).clock (proposed F) :=
  ⟨workerRuns a,fun _ _ w => proposeHit h w⟩

theorem reduceToTrial {q : Chance} (h : ∀ m, uniqueCorrect m q → SingleTrial q m) :
    SearchImplementation q := by
  intro m ok
  cases h m ok with
  | intro T a =>
    cases a with
    | intro k b =>
      cases b with
      | intro d u =>
        cases u with
        | intro F l => exact ⟨_,_,_,_,fullWorker l.left l.right⟩

theorem trialRuntime {q : Chance} (h : Randomized (uniqueOn restricted3) q)
    (impl : ∀ m, uniqueCorrect m q → SingleTrial q m) : InRP satLanguage :=
  randomizedRuntime h (reduceToTrial impl)
#print axioms fullWorker
#print axioms reduceToTrial
#print axioms trialRuntime
end SatReview.Gen.Hist.VM
