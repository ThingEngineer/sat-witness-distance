import Select
namespace SatReview.Gen

theorem sumCons (p : Constants) (a : Env) (x : Wire) (xs : Bus) (w : Nat) :
    prefixSum p a (x :: xs) false (w+1) =
      bit (readW a x) + 2*prefixSum p a xs false w := by
  induction w with
  | zero =>
    rw [prefixSum,prefixSum,prefixSum,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
    exact Nat.one_mul _
  | succ w ih =>
    rw [prefixSum,ih,prefixSum,Nat.mul_add 2,Nat.add_assoc,
      Nat.pow_succ,Nat.mul_comm (2^w) 2,Rank.reassoc]
    rfl

theorem exactWord (p : Constants) (a : Env) (xs : Bus) :
    prefixSum p a xs false xs.length = unsigned a xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.length_cons,sumCons,ih,unsigned]

theorem sameWidth (p : Constants) (a : Env) (xs : Bus) (w : Nat) (e : xs.length = w) :
    prefixSum p a xs false w = unsigned a xs := by
  rw [← e]
  exact exactWord p a xs

theorem truncate (a : Env) (xs : Bus) (w : Nat)
    (h : unsigned a xs < 2^w) : unsigned a (xs.take w) = unsigned a xs := by
  induction w generalizing xs with
  | zero => exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)).symm
  | succ w ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [unsigned,Nat.pow_succ,Nat.mul_comm _ 2] at h
      have small : unsigned a xs < 2^w := by
        cases Nat.lt_or_ge (unsigned a xs) (2^w) with
        | inl s => exact s
        | inr s => exact False.elim (Nat.not_le_of_gt h
            (Nat.le_trans (Nat.mul_le_mul_left 2 s) (Nat.le_add_left _ _)))
      rw [List.take,unsigned,unsigned,ih xs small]

theorem takeSize (xs : Bus) (w : Nat) (h : w ≤ xs.length) :
    (xs.take w).length = w := by
  induction w generalizing xs with
  | zero => rfl
  | succ w ih =>
    cases xs with
    | nil => exact False.elim (Nat.not_lt_zero w h)
    | cons x xs =>
      rw [List.take,List.length_cons]
      exact congrArg Nat.succ (ih xs (Nat.le_of_succ_le_succ h))

theorem shiftedWord (a : Env) (x : Wire) (xs : Bus) (w b : Nat)
    (len : xs.length = w) (hr : unsigned a xs < b) (fitB : 2*b ≤ 2^w) :
    let shifted := x :: xs.take (w-1)
    shifted.length = w ∧ unsigned a shifted = bit (readW a x) + 2*unsigned a xs := by
  cases w with
  | zero =>
    have bpos : 1 ≤ b := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hr
    exact False.elim (Nat.not_succ_le_self 1 (Nat.le_trans (Nat.mul_le_mul_left 2 bpos) fitB))
  | succ w =>
    rw [Nat.pow_succ,Nat.mul_comm (2^w) 2] at fitB
    have fit := Nat.le_of_mul_le_mul_left fitB (Nat.zero_lt_succ 1)
    have ec : w+1-1 = w := rfl
    dsimp
    rw [ec,takeSize xs w (by rw [len]; exact Nat.le_add_right _ 1),
      unsigned,truncate a xs w (Nat.lt_of_lt_of_le hr fit)]
    exact ⟨rfl,rfl⟩

theorem shiftBound (v b : Nat) (h : v < b) (x : Bool) : bit x + 2*v < b+b := by
  have bound : bit x ≤ 1 := by cases x <;> decide
  have ge := Nat.add_le_add h h
  rw [Nat.succ_add,Nat.add_succ] at ge
  have e : 2*v = v+v := by rw [Nat.mul_comm,Nat.mul_succ,Nat.mul_one]
  rw [e,Nat.add_comm (bit x)]
  exact Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add_left bound _)) ge

#print axioms sumCons
#print axioms exactWord
#print axioms sameWidth
#print axioms truncate
#print axioms takeSize
#print axioms shiftedWord
#print axioms shiftBound
end SatReview.Gen

