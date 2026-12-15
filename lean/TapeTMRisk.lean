import TapeTMClasses
namespace SatReview.Gen.Hist.VM.TapeTM
open Names Iso Aff
theorem doubleRisk (t : Nat) {E : Bits → Prop} {d : Nat} (h : Risk d t E) :
    Risk d (loc t) (fun w => E (thin w)) := by
  cases h with
  | intro k z =>
    cases z with
    | intro f p =>
      refine ⟨_,tapes t*f,doubleCount t p.left,?_,?_⟩
      · rw [← Nat.mul_add,p.right.left,locEq,twiceN,tapeMul]
      · rw [rotateProduct,locEq,twiceN,tapeMul]
        exact Nat.mul_le_mul_left _ p.right.right

theorem doubleReal (t : Nat) {E : Bits → Prop} {q : Cuts.Positive} (h : Cuts.meets q t E) :
    Cuts.meets q (loc t) (fun w => E (thin w)) := by
  cases h with
  | intro k p =>
    refine ⟨_,doubleCount t p.left,?_⟩
    intro a
    apply p.right
    apply q.down _ a
    unfold Cuts.le Cuts.probability
    dsimp only
    rw [locEq,twiceN,tapeMul,rotateProduct,← Rank.reassoc]
    exact Nat.le_refl _
#print axioms doubleRisk
#print axioms doubleReal
end SatReview.Gen.Hist.VM.TapeTM
