import SpliceDevice
namespace SatReview.Gen.Hist.VM.Splice
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
theorem combined (xs ys : Bus) (w j : Nat) (a : Env) (h : j ≤ w)
    (sy : ys.length = j) (len : w-j ≤ xs.length) (small : unsigned a xs < 2^(w-j)) :
    (body xs ys w j).length = w ∧
    unsigned a (body xs ys w j) = unsigned a ys + 2^j * unsigned a xs := by
  rw [body,appendSize,sy,takeSize _ _ len,widthSplit h,appendWord,sy,truncate _ _ _ small]
  exact ⟨rfl,rfl⟩
#print axioms combined
end SatReview.Gen.Hist.VM.Splice
