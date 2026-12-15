import SelectHorner
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
-- Only the fixed rational advantage determines this multiplier.
def digits : Nat → Nat → Bits
  | 0,_ => []
  | _+1,0 => []
  | t+1,n+1 => ((n+1)%2 == 1) :: digits t ((n+1)/2)

theorem low (n : Nat) : bit (n%2 == 1) = n%2 := by
  have l := Nat.mod_lt n (show 0 < 2 by decide)
  cases e : n%2 with
  | zero => rfl
  | succ k =>
    rw [e] at l
    have t := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ (Nat.le_of_lt_succ l))
    rw [t]
    rfl

theorem halfSmaller (n : Nat) : (n+1)/2 < n+1 := by
  have e := qrDecomp (n+1) 2
  let u := (n+1)/2
  have l : u+u ≤ n+1 := by
    have g := Nat.le_add_left (2*u) ((n+1)%2)
    have z : 2*u ≤ n+1 := Nat.le_trans g (Nat.le_of_eq e)
    rw [Nat.mul_comm,Nat.mul_succ,Nat.mul_one] at z
    exact z
  cases Nat.lt_or_ge u (n+1) with
  | inl t => exact t
  | inr t =>
    have z := Nat.le_trans (Nat.add_le_add t t) l
    have p := Nat.add_lt_add_left (Nat.succ_pos n) (n+1)
    exact False.elim (Nat.not_le_of_gt p z)

theorem digitsVal {n t : Nat} (l : n ≤ t) : val (digits t n) = n := by
  induction t generalizing n with
  | zero => rw [Nat.eq_zero_of_le_zero l]; rfl
  | succ t ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have h := Nat.le_trans (Nat.le_of_lt_succ (halfSmaller n)) (Nat.le_of_succ_le_succ l)
      rw [digits,valCons,low,ih h,qrDecomp]

def factorWord (L : Nat) := digits (2*square L) (2*square L)

theorem factorVal (L : Nat) : val (factorWord L) = 2*square L :=
  digitsVal (Nat.le_refl _)
#print axioms low
#print axioms halfSmaller
#print axioms digitsVal
#print axioms factorVal
end SatReview.Gen.Hist.VM.Selector
