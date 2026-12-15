import DispatchBranch
namespace SatReview.Gen.Hist.VM.Dispatch
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem supply (q : Chance) (m : Program) (p : Schedule.Params) (P : Program)
    (u : VotingAnswers q m (Enclose.generic p P)) : Direct.VotingImplementation q m :=
  ⟨0,listing (portion p) P,(Dispatch.price (tapeClock q m) (request (portion p) P)).clock,
    Enclose.generic p P,branch p P (tapeClock q m) (Walsh.sideLength q),u⟩
theorem implemented (q : Chance) (m : Program) : Direct.VotingImplementation q m := by
  have u := Enclose.faithful q m
  rw [Enclose.answer] at u
  exact supply q m (Schedule.params q m) (Enclose.machine q m) u
theorem randomizedSAT {q : Chance} (h : Randomized (uniqueOn restricted3) q) :
    InRP satLanguage :=
  Direct.votingRuntime h (fun m _ => implemented q m)
theorem randomizedHardness {q : Chance} (c : Complete satLanguage)
    (h : Randomized (uniqueOn restricted3) q) : RPEqNP :=
  Direct.votingHardness c (fun m _ => implemented q m) h
#print axioms supply
#print axioms implemented
#print axioms randomizedSAT
#print axioms randomizedHardness
end SatReview.Gen.Hist.VM.Dispatch
