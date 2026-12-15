import HashLaw
namespace SatReview.Gen.Hist.Iso
open Names
theorem termwise (f g : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i ≤ g i) :
    sumFirst f n ≤ sumFirst g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih (fun i l => h i (Nat.lt_trans l (Nat.lt_succ_self _))))
      (h n (Nat.lt_succ_self _))

theorem sumRight (f : Nat → Nat) (d n : Nat) :
    sumFirst (fun i => f i*d) n = sumFirst f n*d := by
  rw [sumCongr _ (fun i => d*f i) n (fun i _ => Nat.mul_comm (f i) d),scaleSum,Nat.mul_comm]

theorem coinSum (t n : Nat) (f : Nat → Bits → Nat) :
    coinTotal t (fun b => sumFirst (fun i => f i b) n) =
    sumFirst (fun i => coinTotal t (f i)) n := by
  induction n with
  | zero => exact coinZero t
  | succ n ih =>
    exact (coinAdd t (fun b => sumFirst (fun i => f i b) n) (f n)).trans
      (congrArg (fun x => x+coinTotal t (f n)) ih)

def live (n j : Nat) (f : Nat → Nat) (x : Nat) (b : Bits) :=
  f x * passBit n j (asBit x) b

def kept (n j : Nat) (f : Nat → Nat) (b : Bits) :=
  sumFirst (fun x => live n j f x b) (2^n)

theorem liveMean (n j : Nat) (f : Nat → Nat) (x : Nat) :
    2^j * coinTotal (hashBits n j) (live n j f x) = f x * tapes (hashBits n j) := by
  unfold live
  rw [coinScale,rotateProduct,firstHash]

theorem keptMean (n j : Nat) (f : Nat → Nat) :
    2^j * coinTotal (hashBits n j) (kept n j f) = sumFirst f (2^n)*tapes (hashBits n j) := by
  unfold kept
  rw [coinSum _ _ (live n j f),← scaleSum,← sumRight]
  exact sumCongr _ _ _ (fun x _ => liveMean n j f x)

theorem separated {n x y : Nat} (u : x < 2^n) (v : y < 2^n) (h : x ≠ y) :
    ¬ agree n (asBit x) (asBit y) := by
  intro e
  exact h (digitsInject x y n e ((shiftSmall n x u).trans (shiftSmall n y v).symm))
#print axioms termwise
#print axioms sumRight
#print axioms coinSum
#print axioms liveMean
#print axioms keptMean
#print axioms separated
end SatReview.Gen.Hist.Iso
