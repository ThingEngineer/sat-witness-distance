import IsolationRate
namespace SatReview.Gen.Hist.Iso
open Names
theorem bracket (n : Nat) {w : Nat} (p : 0 < w) (l : w ≤ 2^n) :
    ∃ j, 0 < j ∧ j ≤ n+1 ∧ 2^j ≤ 4*w ∧ 2*w ≤ 2^j := by
  induction n with
  | zero =>
    have u := Nat.le_antisymm l (show 1 ≤ w from p)
    rw [u]
    exact ⟨1,by decide,by decide,by decide,by decide⟩
  | succ n ih =>
    cases Nat.lt_or_ge (2^n) w with
    | inr h =>
      cases ih h with
      | intro j v => exact ⟨j,v.left,Nat.le_trans v.right.left (Nat.le_succ _),v.right.right⟩
    | inl h =>
      refine ⟨n+2,Nat.zero_lt_succ _,Nat.le_refl _,?_,?_⟩
      · rw [Nat.pow_succ,Nat.pow_succ,Rank.reassoc,Nat.mul_comm]
        exact Nat.mul_le_mul_left 4 (Nat.le_of_lt h)
      · rw [Nat.pow_succ,Nat.mul_comm (2^(n+1))]
        exact Nat.mul_le_mul_left 2 l

theorem someLevel {n : Nat} {f : Nat → Nat} (a : bounded n f) (p : 0 < sumFirst f (2^n)) :
    ∃ j, 0 < j ∧ j ≤ n+1 ∧
      tapes (hashBits n j) ≤ 8*coinTotal (hashBits n j) (fun b => bit (isolated n j f b)) := by
  have l := termwise f (fun _ => 1) (2^n) a
  rw [addConst,Nat.mul_one] at l
  cases bracket n p l with
  | intro j u => exact ⟨j,u.left,u.right.left,isolationRate a u.right.right.left u.right.right.right⟩

theorem findPositive {f : Nat → Nat} {n : Nat} (p : 0 < sumFirst f n) :
    ∃ i, i < n ∧ 0 < f i := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ p)
  | succ n ih =>
    cases Nat.eq_zero_or_pos (f n) with
    | inr h => exact ⟨n,Nat.lt_succ_self _,h⟩
    | inl h =>
      rw [sumFirst,h,Nat.add_zero] at p
      cases ih p with
      | intro i u => exact ⟨i,Nat.lt_trans u.left (Nat.lt_succ_self _),u.right⟩

theorem uniquePositive {f : Nat → Nat} {n x y : Nat} (p : sumFirst f n = 1)
    (u : x < n) (v : y < n) (a : 0 < f x) (b : 0 < f y) : x = y := by
  cases decEq x y with
  | isTrue e => exact e
  | isFalse e =>
    have h := termwise (fun i => hit i x + hit i y) f n (by
      intro i _
      dsimp only
      cases decEq x i with
      | isTrue g =>
        cases g
        rw [yesHit,noHit _ _ (Ne.symm e),Nat.add_zero]; exact a
      | isFalse g =>
        rw [noHit _ _ g,Nat.zero_add]
        cases decEq y i with
        | isTrue t => cases t; rw [yesHit]; exact b
        | isFalse t => rw [noHit _ _ t]; exact Nat.zero_le _)
    rw [addSums,hitSum,hitSum,if_pos u,if_pos v,p] at h
    exact False.elim (Nat.not_succ_le_self 1 h)
#print axioms bracket
#print axioms someLevel
#print axioms findPositive
#print axioms uniquePositive
end SatReview.Gen.Hist.Iso
