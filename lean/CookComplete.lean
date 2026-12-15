import CookSeal
namespace SatReview.Gen.Hist.VM.Cook
open Names Iso Aff Selector
def generator (p : Tableau.Spec) := connect (connect (Cook.emit p) Cook.clean) seal
def charge (p : Tableau.Spec) :=
  let opening := (clockBudget (Cook.fee p).clock).add (clockBudget cleanFee.clock)
  let closing := (applyBudget prefixFee.clock (clockBudget (outputSize p).clock)).add (Budget.fixed 1)
  opening.add closing

theorem converts (p : Tableau.Spec) : Converts (generator p) 10 (Cook.charge p).clock
    (Numbered.transform p) := by
  intro x
  let y := payload p x
  refine ⟨[[],[],[],[],tally y.length,[],[]],?_⟩
  have u := Runs.grow (sealed y)
    (Nat.add_le_add_right (monotoneClock prefixFee.clock (produced p x)) 1)
  exact Runs.grow (((emitted p x).thenRun (cleaned p x)).thenRun u)
    ((Cook.charge p).covers _)

theorem satComplete : Complete satLanguage :=
  Numbered.completenessOfEmitter (fun p => ⟨_,_,_,converts p⟩)

theorem deterministic {e : Exponent} (h : Deterministic restricted3 (Beyond e)) : PEqNP :=
  DetGuest.deterministicHardness satComplete h

theorem randomized {q : Chance} (h : Randomized (uniqueOn restricted3) q) : RPEqNP :=
  Dispatch.randomizedHardness satComplete h
#print axioms converts
#print axioms satComplete
#print axioms deterministic
#print axioms randomized
end SatReview.Gen.Hist.VM.Cook
