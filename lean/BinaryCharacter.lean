import FourWiseVotes
namespace SatReview.Gen.Hist.Walsh
open Names
-- Add code words coordinate by coordinate modulo two, low bit first.
def joinCode : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | k+1,a,b => 2*joinCode k (a/2) (b/2) + if a%2 = b%2 then 0 else 1

def character : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | k+1,a,t =>
    let r := character k (a/2) (t/2)
    if t%2 = 0 then r else if a%2 = 0 then r else !r

def chi (k a t : Nat) := sign (character k a t)

theorem halves {k a : Nat} (h : a < 2^(k+1)) : a/2 < 2^k := by
  rw [Nat.pow_succ,Nat.mul_comm] at h
  exact earlyQuot (by decide) h

theorem joinBound (k a b : Nat) : joinCode k a b < 2^k := by
  induction k generalizing a b with
  | zero => exact Nat.zero_lt_succ _
  | succ k ih =>
    have h : (if a%2 = b%2 then 0 else 1) < 2 := by
      cases decEq (a%2) (b%2) with
      | isTrue u => rw [if_pos u]; decide
      | isFalse u => rw [if_neg u]; decide
    rw [joinCode,Nat.pow_succ,Nat.mul_comm 2]
    exact rowMajor (ih _ _) h

theorem joinSplit (k a b : Nat) :
    joinCode (k+1) a b / 2 = joinCode k (a/2) (b/2) ∧
    joinCode (k+1) a b % 2 = if a%2 = b%2 then 0 else 1 := by
  have l : (if a%2 = b%2 then 0 else 1) < 2 := by
    cases decEq (a%2) (b%2) with
    | isTrue u => rw [if_pos u]; decide
    | isFalse u => rw [if_neg u]; decide
  have e := qrAt (i:=joinCode k (a/2) (b/2)) (x:=joinCode (k+1) a b) (by decide) l rfl
  exact ⟨e.left.symm,e.right.symm⟩

theorem joinCancel {k a b : Nat} (x : a < 2^k) (y : b < 2^k)
    (q : joinCode k a b = 0) : a = b := by
  induction k generalizing a b with
  | zero =>
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ x)).trans
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ y)).symm
  | succ k ih =>
    have h := joinSplit k a b
    rw [q] at h
    have u := ih (halves x) (halves y) h.left.symm
    have v : a%2 = b%2 := by
      cases decEq (a%2) (b%2) with
      | isTrue e => exact e
      | isFalse e =>
        have t := h.right
        rw [if_neg e] at t
        exact False.elim (Nat.noConfusion t)
    exact (qrDecomp a 2).symm.trans (by rw [u,v,qrDecomp])

theorem chiZero (k t : Nat) : chi k 0 t = num 1 := by
  have h (n r : Nat) : character n 0 r = true := by
    induction n generalizing r with
    | zero => rfl
    | succ n ih =>
      rw [character]
      dsimp only
      rw [show 0/2 = 0 from rfl,ih,if_pos (by decide : 0%2 = 0)]
      cases decEq (r%2) 0 with
      | isTrue e => rw [if_pos e]
      | isFalse e => rw [if_neg e]
  rw [chi,h]; rfl
#print axioms halves
#print axioms joinBound
#print axioms joinSplit
#print axioms joinCancel
#print axioms chiZero
end SatReview.Gen.Hist.Walsh
