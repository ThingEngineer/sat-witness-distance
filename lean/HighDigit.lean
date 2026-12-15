import AddressBus
namespace SatReview.Gen.Hist
open Names
theorem highDigit (p v u j : Nat) (lt : u < 2^p) :
    digit (2^p*v+u) (p+j) = digit v j := by
  induction p generalizing u with
  | zero =>
    have h : u = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
    rw [h,Nat.zero_add,Nat.add_zero,Nat.pow_zero,Nat.one_mul]
  | succ p ih =>
    have e : 2*(2^p*v+u/2)+u%2 = 2^(p+1)*v+u := by
      have h := qrDecomp u 2
      rw [Nat.add_comm] at h
      rw [Nat.mul_add,← Rank.reassoc,Nat.add_assoc,h,Nat.pow_succ,Nat.mul_comm 2 (2^p)]
    have g := qrAt (Nat.zero_lt_succ 1) (Nat.mod_lt u (Nat.zero_lt_succ 1)) e
    have l : u/2 < 2^p := by
      cases Nat.lt_or_ge (u/2) (2^p) with
      | inl t => exact t
      | inr t =>
        have h := Nat.mul_le_mul_left 2 t
        have m : 2*(u/2) ≤ u := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq (qrDecomp u 2))
        rw [Nat.pow_succ,Nat.mul_comm] at lt
        exact False.elim (Nat.not_le_of_gt lt (Nat.le_trans h m))
    rw [Nat.succ_add]
    have f : digit (2^(p+1)*v+u) (p+j+1) = digit ((2^(p+1)*v+u)/2) (p+j) := by
      unfold digit
      rw [shiftSplit]
    rw [g.left.symm] at f
    exact f.trans (ih _ l)

theorem asGrid (p t : Nat) : 2^p*(t/2^p)+t%2^p = t := by
  rw [Nat.add_comm,qrDecomp]

#print axioms highDigit
#print axioms asGrid
end SatReview.Gen.Hist
