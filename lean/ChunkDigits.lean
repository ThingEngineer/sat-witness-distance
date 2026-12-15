import FourthBlocks
namespace SatReview.Gen.Hist
open Names
-- Offsets count bits after removing the global orientation bit.
def agreeBits (p j s t : Nat) :=
  ∀ r, r < p → digit s (j+r) = digit t (j+r)

def placeChunk (p i v : Nat) := 2^(p*i)*v

variable {p n i j v : Nat}

theorem blockLow (t : Nat) (l : i < n) :
    unpackBlocks (2^p) n t i < 2^p := by
  induction n generalizing i t with
  | zero => exact False.elim (Nat.not_lt_zero _ l)
  | succ n ih =>
    cases i with
    | zero => exact Nat.mod_lt t (powPos _)
    | succ i => exact ih _ (Nat.lt_of_succ_lt_succ l)

theorem blockDigit (t : Nat) (l : i < n) (r : Nat) (h : r < p) :
    digit (unpackBlocks (2^p) n t i) r = digit t (p*i+r) := by
  induction n generalizing i t with
  | zero => exact False.elim (Nat.not_lt_zero _ l)
  | succ n ih =>
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add]
      exact modDigit _ _ _ h
    | succ i =>
      rw [unpackBlocks,pushSeq,ih _ (Nat.lt_of_succ_lt_succ l),Nat.mul_succ,
        Nat.add_comm (p*i) p,Nat.add_assoc,tailDigits t p]

theorem placedDigit (p i v r : Nat) :
    digit (placeChunk p i v) (p*i+r) = digit v r :=
  highDigit (p*i) v 0 r (powPos _)

theorem placedHere (t : Nat) (l : i < n) :
    agreeBits p (p*i) (placeChunk p i (unpackBlocks (2^p) n t i)) t := by
  intro r h
  rw [placedDigit,blockDigit t l r h]

theorem placedElse (l : v < 2^p) (h : i ≠ j) :
    agreeBits p (p*j) (placeChunk p i v) 0 := by
  intro r hr
  cases Nat.lt_or_ge j i with
  | inl b =>
    have m := Nat.mul_le_mul_left p b
    rw [Nat.mul_succ] at m
    exact lowDigit (p*i) v 0 _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr _) m)
  | inr b =>
    have a : i < j := Nat.lt_of_le_of_ne b h
    have m := Nat.mul_le_mul_left p a
    rw [Nat.mul_succ] at m
    have u : placeChunk p i v < 2^(p*j) := by
      cases Nat.le.dest m with
      | intro k e =>
        rw [← e,powerSum,powerSum]
        exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left l (powPos _))
          (by have a := Nat.mul_le_mul_left (2^(p*i)*2^p) (show 1 ≤ 2^k from powPos k)
              rw [Nat.mul_one] at a
              exact a)
    have q := highDigit (p*j) 0 (placeChunk p i v) r u
    rw [Nat.mul_zero,Nat.zero_add] at q
    have z := highDigit (p*j) 0 0 r (powPos _)
    rw [Nat.mul_zero] at z
    exact q.trans z.symm
#print axioms blockLow
#print axioms blockDigit
#print axioms placedDigit
#print axioms placedHere
#print axioms placedElse
end SatReview.Gen.Hist
