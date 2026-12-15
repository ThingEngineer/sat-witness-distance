import ScheduleSimulation
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
def LocalVoting (q : Chance) (m : Program) :=
  ∃ C, ClientRuns C (params q m) (tapeClock q m) (Walsh.sideLength q) ∧ Models C q m

theorem votingImplementation {q : Chance} {m : Program} (a : LocalVoting q m) :
    Direct.VotingImplementation q m := by
  cases a with
  | intro C h => exact ⟨_,_,_,_,onlineBranch h.left,clientAnswers h.right⟩

theorem scheduleRuntime {q : Chance} (h : Randomized (uniqueOn restricted3) q)
    (impl : ∀ m, uniqueCorrect m q → LocalVoting q m) : InRP satLanguage :=
  Direct.votingRuntime h (fun m v => votingImplementation (impl m v))

theorem scheduleHardness {q : Chance} (c : Complete satLanguage)
    (impl : ∀ m, uniqueCorrect m q → LocalVoting q m)
    (h : Randomized (uniqueOn restricted3) q) : RPEqNP :=
  Direct.votingHardness c (fun m v => votingImplementation (impl m v)) h
#print axioms votingImplementation
#print axioms scheduleRuntime
#print axioms scheduleHardness
end SatReview.Gen.Hist.VM.Schedule
