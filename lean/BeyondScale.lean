import BaseSearch
namespace SatReview.Gen.Hist
open Names
variable {D L : Nat}

theorem powReflect {x y k : Nat} (p : 0 < k) (h : x^k ≤ y^k) : x ≤ y := by
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ p)
  | succ k =>
    cases Nat.lt_or_ge y x with
    | inr u => exact u
    | inl l =>
      rw [Nat.pow_succ,Nat.pow_succ] at h
      have e := Nat.mul_le_mul_right y (Nat.pow_le_pow_of_le_left (Nat.le_of_lt l) k)
      exact False.elim (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left l
        (powerPositive (Nat.lt_of_le_of_lt (Nat.zero_le _) l) k)) (Nat.le_trans h e))

def exponentFits (a : Exponent) (L : Nat) :=
  (L+L+16)*a.a ≤ (L-4)*a.b

theorem beyondSlack (a : Exponent) (u : exponentFits a L) (p : 0 < D) (N : Nat)
    (h : N ≤ D^(L+L+16)) :
    slackEnough (Beyond a) N (2*D^(L-4)) := by
  intro t e
  rw [twiceN]
  cases e with
  | inl g => exact Nat.le_trans g (Nat.le_add_right _ _)
  | inr g =>
    have l : (t+t-N)^a.b ≤ (2*D^(L-4))^a.b := by
      rw [powerTimes,powerRepeat]
      have q := Nat.pow_le_pow_of_le_left h a.a
      rw [powerRepeat] at q
      exact Nat.le_trans g (Nat.mul_le_mul_left _ (Nat.le_trans q (Nat.pow_le_pow_of_le_right p u)))
    have v := powReflect (Nat.lt_of_le_of_lt (Nat.zero_le _) a.small) l
    cases Nat.lt_or_ge (t+t) N with
    | inl lt => exact Nat.le_trans (Nat.le_of_lt lt) (Nat.le_add_right _ _)
    | inr ge =>
      have w := Nat.add_le_add_left v N
      rw [widthSplit ge] at w
      exact w

theorem largeSlack (p : 1048576 ≤ D) (l : 18 ≤ L) :
    2*((2*D^2)*four (D^(L-3))) ≤ D^L := by
  have u : 3 ≤ L := Nat.le_trans (by decide) l
  have t : 16*D^2 ≤ D^3 := by
    rw [Nat.pow_succ D 2,Nat.mul_comm _ D]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (by decide) p)
  rw [fourMul,mulPair 2 _ 4,← Rank.reassoc 2,← Rank.reassoc _ (D^2)]
  exact Nat.le_trans (Nat.mul_le_mul_right _ t) (Nat.le_of_eq
    ((powerSum D 3 (L-3)).symm.trans (congrArg (fun j => D^j) (widthSplit u))))

theorem largeSplit (p : 1048576 ≤ D) (l : 18 ≤ L) :
    2*(2*D^(L-4)) ≤ D^(L-3) ∧ D^15 ≤ D^(L-3) := by
  have v : 15 ≤ L-3 := by
    apply plusCancel (a:=3)
    rw [widthSplit (Nat.le_trans (show 3 ≤ 18 from by decide) l)]
    exact l
  have e : 1+(L-4) = L-3 := by
    apply Rank.cancelEq (a:=3)
    rw [← Nat.add_assoc,widthSplit (Nat.le_trans (show 4 ≤ 18 from by decide) l),
      widthSplit (Nat.le_trans (show 3 ≤ 18 from by decide) l)]
  refine ⟨?_,Nat.pow_le_pow_of_le_right (Nat.lt_of_lt_of_le (by decide) p) v⟩
  rw [← Rank.reassoc]
  have g := Nat.mul_le_mul_right (D^(L-4)) (Nat.le_trans (show 4 ≤ 1048576 from by decide) p)
  have t : D^1 = D := Nat.one_mul _
  have u := powerSum D 1 (L-4)
  rw [e,t] at u
  exact Nat.le_trans g (Nat.le_of_eq u.symm)

theorem chooseExponent (a : Exponent) (z : 18 ≤ L) (h : 16*a.a+4*a.b ≤ L) :
    exponentFits a L := by
  have l := Nat.mul_le_mul_left L a.small
  rw [Nat.mul_succ,Nat.mul_add,← Rank.addProduct] at l
  have u := Nat.le_trans (Nat.add_le_add_left h _) l
  rw [← Nat.add_assoc,← Rank.addProduct,Nat.add_comm _ (4*a.b)] at u
  have e := congrArg (fun n => n*a.b)
    (widthSplit (Nat.le_trans (show 4 ≤ 18 from by decide) z))
  dsimp only at e
  rw [Rank.addProduct] at e
  rw [← e] at u
  exact plusCancel u

def wideGap (D L : Nat) : Input → Nat := fun _ => D^(L-3)

def sizeFits (base : Input) (D L : Nat) :=
  ∀ a q, Reach (driver (cutoffLoss (wideGap D L))) a base q →
    q.maps.length < cap (D^10) base → threshold q ≤ q.limit →
    (owners q).length ≤ D^(L+L+16)

#print axioms powReflect
#print axioms beyondSlack
#print axioms largeSlack
#print axioms largeSplit
#print axioms chooseExponent
end SatReview.Gen.Hist
