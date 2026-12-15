import MatrixLoop
namespace SatReview.Gen.Hist.VM.Matrix
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem foldCount (xs : Signals) (p : Build Aux 0) (i : Nat) :
    (MatchRow.fold p xs i).next = (p i).next+xs.length := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    have t := ih (MatchRow.more p x)
    rw [List.length_cons]
    exact t.trans (Nat.add_right_comm (p i).next 1 xs.length)
theorem signCount (xs : Signals) (n k : Nat) :
    (MatchRow.signs xs n k).length = xs.length := by
  induction xs generalizing k with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ (ih (k+1))
theorem incrementBound (xs ys : Signals) (p : Nat × Bits) (i : Nat) :
    (part xs ys p i).next ≤ i+xs.length := by
  let z := signsFor xs p.fst
  let t := indicator z i
  have h : (part xs ys p i).next = t.next := Stamp.sameNext t.value p.snd ys t.next
  have l (us : Signals) : (indicator us i).next ≤ i+us.length := by
    cases us with
    | nil => exact Nat.le_refl _
    | cons x vs =>
      exact Nat.le_trans (Nat.le_of_eq (foldCount vs (Gen.done x) i)) (Nat.le_succ _)
  rw [h,← signCount xs p.fst 0]
  exact l z
def limit (s : Nat) := s+s*s
def spaceCost : Budget space :=
  together ((together ((Budget.fixed 2).mul (together Budget.size ((Budget.fixed 2).mul Budget.size)))
    (Budget.fixed 1)).mul (Budget.fixed 15)) Budget.size
def limitCost : Budget limit := together Budget.size (Budget.size.mul Budget.size)
#print axioms foldCount
#print axioms signCount
#print axioms incrementBound
end SatReview.Gen.Hist.VM.Matrix
