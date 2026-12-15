import FrameSearch
namespace SatReview.Gen.Hist
open Names
theorem deltaSwap (a b : Nat) : delta a b = delta b a := by
  cases deltaSplit a b with
  | inl h => exact (gapEq h).right.symm
  | inr h => exact (gapEq h).left.symm

theorem perturb (a b c d : Nat) :
    Near (delta (a+c) (b+d)) (delta a b) (delta c d) := by
  refine ⟨deltaAdd _ _ _ _,?_⟩
  have h := deltaTriangle (a+c) (b+c) (b+d)
  rw [deltaShift,Nat.add_comm b c,Nat.add_comm b d,deltaShift,Nat.add_comm d b] at h
  exact h

theorem extremeCoeff (w : Coeff) (d : Nat) :
    ∃ M, square M ≤ coeffSize d w ∧
      ∀ i, i < d → delta (w i true) (w i false) ≤ M := by
  induction d with
  | zero => exact ⟨0,Nat.le_refl _,fun i h => False.elim (Nat.not_lt_zero i h)⟩
  | succ d ih =>
    cases ih with
    | intro m h =>
      let u := delta (w d true) (w d false)
      cases Nat.lt_or_ge u m with
      | inl l =>
        refine ⟨m,Nat.le_trans h.left (Nat.le_add_right _ (square u)),?_⟩
        intro i hi
        cases Nat.lt_or_ge i d with
        | inl k => exact h.right i k
        | inr k => rw [Nat.le_antisymm (Nat.le_of_lt_succ hi) k]; exact Nat.le_of_lt l
      | inr g =>
        refine ⟨u,Nat.le_add_left _ _,?_⟩
        intro i hi
        cases Nat.lt_or_ge i d with
        | inl k => exact Nat.le_trans (h.right i k) g
        | inr k => rw [Nat.le_antisymm (Nat.le_of_lt_succ hi) k]; exact Nat.le_refl _

def removePair (w : Coeff) (i : Nat) := if w i true ≤ w i false then w i true else w i false
def pureCoeff (w : Coeff) (i : Nat) (b : Bool) := w i b - removePair w i

theorem trimPair (w : Coeff) (i : Nat) (b : Bool) :
    pureCoeff w i b + removePair w i = w i b ∧
    pureCoeff w i b ≤ delta (w i true) (w i false) := by
  have h : removePair w i ≤ w i b := by
    unfold removePair
    cases Nat.lt_or_ge (w i false) (w i true) with
    | inl l =>
      rw [if_neg (Nat.not_le_of_gt l)]
      cases b
      · exact Nat.le_refl _
      · exact Nat.le_of_lt l
    | inr g =>
      rw [if_pos g]
      cases b
      · exact g
      · exact Nat.le_refl _
  refine ⟨(Nat.add_comm _ _).trans (widthSplit h),?_⟩
  unfold pureCoeff removePair delta
  cases Nat.lt_or_ge (w i false) (w i true) with
  | inl l =>
    rw [if_neg (Nat.not_le_of_gt l),if_neg (Nat.not_le_of_gt l)]
    cases b
    · rw [Nat.sub_self]; exact Nat.zero_le _
    · exact Nat.le_refl _
  | inr g =>
    rw [if_pos g,if_pos g]
    cases b
    · exact Nat.le_refl _
    · rw [Nat.sub_self]; exact Nat.zero_le _

#print axioms deltaSwap
#print axioms perturb
#print axioms extremeCoeff
#print axioms trimPair
end SatReview.Gen.Hist
