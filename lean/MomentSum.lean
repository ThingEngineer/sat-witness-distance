import Moment
namespace SatReview.Gen.Hist
open Names
def firstTotal (A C : Nat) (f : Nat → Nat) (bs : Nat → Box) (n : Nat) :=
  sumFirst (fun i => linear C (A*mixed f (bs i))) n
def secondTotal (A : Nat) (f : Nat → Nat) (bs : Nat → Box) (n : Nat) :=
  sumFirst (fun i => square (A*mixed f (bs i))) n
def hitTotal (N g : Nat) (f : Nat → Nat) (bs : Nat → Box) (n : Nat) :=
  sumFirst (fun i => hits N g f (bs i)) n

theorem momentSum (N g A C : Nat) (f : Nat → Nat) (bs : Nat → Box) (n : Nat) :
    firstTotal A C f bs n ≤ n*linear C (A*four g) +
      (secondTotal A f bs n + square C*hitTotal N g f bs n) := by
  unfold firstTotal secondTotal hitTotal
  induction n with
  | zero =>
    rw [Nat.zero_mul,sumFirst,sumFirst,sumFirst,Nat.mul_zero]
    exact Nat.le_refl _
  | succ n ih =>
    rw [sumFirst,sumFirst,sumFirst,Nat.mul_add,Nat.succ_mul]
    have a := Nat.add_le_add ih (momentPoint N g A C f (bs n))
    rw [swapPair,swapPair (sumFirst _ n)] at a
    exact a

structure Moments (N g A C L : Nat) (f : Nat → Nat) (bs : Nat → Box) (n : Nat) : Prop where
  positive : 0 < L
  lower : n*linear C (A*four g) + (n*L+n*L) ≤ firstTotal A C f bs n
  upper : secondTotal A f bs n ≤ n*L

theorem hitBound {N g A C L n : Nat} {f : Nat → Nat} {bs : Nat → Box}
    (h : Moments N g A C L f bs n) :
    n*L ≤ square C*hitTotal N g f bs n := by
  have u := plusCancel (Nat.le_trans h.lower (momentSum N g A C f bs n))
  exact plusCancel (Nat.le_trans u (Nat.add_le_add_right h.upper _))

#print axioms momentSum
#print axioms hitBound
end SatReview.Gen.Hist
