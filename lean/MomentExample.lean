import GridCriterion
namespace SatReview.Gen.Hist
open Names
-- Four addresses in row-major order, alternating losses 0 and 2.
def checker (j : Nat) := if j = 0 ∨ j = 3 then 0 else 2
theorem checkerMoments : Moments 1 0 1 4 4 checker (rectangle 4 2) 16 := by
  refine ⟨by decide,?_,?_⟩
  · exact Nat.le_refl 128
  · exact Nat.le_refl 64

theorem checkerRate : 2*4 ≤ 32*farCount 1 0 checker 0 4 :=
  momentRate (rectBalance 2 2 (by decide) (by decide)) checkerMoments (Nat.le_refl 128)

theorem checkerTies : farCount 1 1 checker 0 4 = 0 := by rfl

#print axioms checkerMoments
#print axioms checkerRate
#print axioms checkerTies
end SatReview.Gen.Hist
