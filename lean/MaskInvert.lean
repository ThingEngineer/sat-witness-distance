import MaskReturn
namespace SatReview.Gen.Hist.VM.Mask
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy
theorem maskSafe {d : Nat} (xs : Signals) (f : Nat → Nat) (j k : Nat)
    (h : small d xs) : small d (maskAt xs f j k) ∧
      (maskAt xs f j k).length = xs.length := by
  induction xs generalizing k with
  | nil => exact ⟨True.intro,rfl⟩
  | cons x xs ih =>
    have u := ih (k+1) h.right
    have b : short d (chosen x (digit (f k) j)) := by
      cases digit (f k) j
      · exact Nat.zero_le _
      · exact h.left
    exact ⟨⟨b,u.left⟩,congrArg Nat.succ u.right⟩

def backward := put 7 false ;; each 8 reverseItem
theorem backwardOk {d : Nat} (xs : Signals) (h : small d xs)
    (l : xs.length ≤ d) (g : Bits) (i : Nat) (r : Bank) :
    Good d backward
      (station g i [] (Grove.stream xs.reverse []) ++ ([]::markers xs.length [false]::r))
      (Grove.stage g i xs ++ r) := by
  have t := signedWalk xs.reverse (everyRev h) i g [] [false] r
  rw [reverseSize,reversedTwice] at t
  have p := write d (station g i [] (Grove.stream xs.reverse [])) []
    (markers xs.length [false]::r) false
  exact p.next (Forge.Walk.exit
    (station g i (Grove.stream xs []) [] ++ [markers xs.length [false]]) [] r t l)
#print axioms maskSafe
#print axioms backwardOk
end SatReview.Gen.Hist.VM.Mask
