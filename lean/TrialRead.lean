import TrialFull
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
theorem nextFrame (xs : Bus) (j : Nat) (z : Wire) (l : j < xs.length) :
    xs.drop j = xs.getD j z :: xs.drop (j+1) ∧ xs.getD j z ∈ xs := by
  induction xs generalizing j with
  | nil => exact False.elim (Nat.not_lt_zero _ l)
  | cons a s ih =>
    cases j with
    | zero => exact ⟨rfl,List.Mem.head _⟩
    | succ j =>
      have h := ih j (Nat.lt_of_succ_lt_succ l)
      exact ⟨h.left,List.Mem.tail _ h.right⟩

theorem consumed (xs : Bus) : xs.drop xs.length = [] := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem readyCons {d : Nat} {x : Wire} {xs : Bus} (a : Fits d x) (b : Ready d xs) :
    Ready d (x::xs) := by
  intro y h
  cases h with
  | head => exact a
  | tail _ u => exact b _ u

theorem emptyReady (d : Nat) : Ready d [] := by
  intro x h
  cases h

theorem readyRev {d : Nat} {xs : Bus} (h : Ready d xs) : Ready d xs.reverse :=
  fun _ l => h _ ((reverseLists _ _).mp l)
#print axioms nextFrame
#print axioms consumed
#print axioms readyCons
#print axioms emptyReady
#print axioms readyRev
end SatReview.Gen.Hist.VM.Trial
