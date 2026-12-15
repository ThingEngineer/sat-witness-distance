import DualRows
namespace SatReview.Gen.Hist
open Names
theorem productDual (x y : Aux) : Dual (timesRel x y) := by
  unfold timesRel
  apply bindDual (majDual _ _ _)
  intro _
  apply bindDual (majDual _ _ _)
  intro _
  exact bindDual (majDual _ _ _) (fun _ => majDual _ _ _)

theorem pairsDual {f : Aux → Aux → Build Aux 0} (h : ∀ x y, Dual (f x y))
    (xs ys : Signals) : Dual (pairsOf f xs ys) := by
  unfold pairsOf
  exact bindDual (eachDual (fun x => eachDual (h x) _) _) (fun _ => doneDual _)

theorem axisDual (xs : Signals) (bs : Axis) : Dual (axisRun xs bs) := by
  induction bs generalizing xs with
  | nil => exact doneDual _
  | cons b bs ih =>
    rw [axisRun]
    apply bindDual (tableDual _ _)
    intro u
    cases bs.isEmpty
    · rw [if_neg (by decide)]
      exact bindDual (ih _) (fun _ => pairsDual productDual _ _)
    · exact doneDual _

theorem terminalsDual (xs : Signals) (ps : Pairs) : Dual (terminals xs ps) := by
  induction ps generalizing xs with
  | nil => exact doneDual _
  | cons ab ps ih =>
    cases ab with
    | mk a b =>
      rw [terminals]
      apply bindDual (axisDual _ _)
      intro _
      apply bindDual (axisDual _ _)
      intro _
      apply bindDual (pairsDual (fun x y => majDual x y root true) _ _)
      intro _
      exact bindDual (ih _) (fun _ => doneDual _)

#print axioms productDual
#print axioms pairsDual
#print axioms axisDual
#print axioms terminalsDual
end SatReview.Gen.Hist
