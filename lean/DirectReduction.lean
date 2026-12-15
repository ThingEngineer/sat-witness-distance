import DirectClock
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
-- The only decoder component left to supply is the voting branch.
def VotingImplementation (q : Chance) (m : Program) :=
  ∃ k V e G,
    BranchRuns (tapeClock q m) (Walsh.sideLength q) true V k e G ∧ VotingAnswers q m G

theorem completeBranches {q : Chance} {m : Program} (v : VotingImplementation q m) :
    Branches q m := by
  cases v with
  | intro k v =>
    cases v with
    | intro V v =>
      cases v with
      | intro e v =>
        cases v with
        | intro G h =>
          exact ⟨k,code,V,_,e,answer,G,implementation _ _ k,h.left,answers q,h.right⟩

theorem votingRuntime {q : Chance} (h : Randomized (uniqueOn restricted3) q)
    (impl : ∀ m, uniqueCorrect m q → VotingImplementation q m) : InRP satLanguage :=
  selectorRuntime h (fun m u => completeBranches (impl m u))

theorem votingHardness {q : Chance} (c : Complete satLanguage)
    (impl : ∀ m, uniqueCorrect m q → VotingImplementation q m)
    (h : Randomized (uniqueOn restricted3) q) : RPEqNP :=
  selectorHardness c (fun m u => completeBranches (impl m u)) h
#print axioms completeBranches
#print axioms votingRuntime
#print axioms votingHardness
end SatReview.Gen.Hist.VM.Direct
