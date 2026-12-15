import SignedRing
namespace SatReview.Gen.Hist.Walsh
open Names
def total (f : Nat → Z) : Nat → Z
  | 0 => num 0
  | n+1 => total f n + f n

theorem flipAdd (a b c d : Z) : (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [aa,← aa b,ac b c,aa c,aa]

theorem flipMul (a b c d : Z) : (a*b)*(c*d) = (a*c)*(b*d) := by
  rw [ma,← ma b,mc b c,ma c,ma]

theorem rot (a b c : Z) : a*(b*c) = b*(a*c) := by rw [← ma,mc a b,ma]

theorem totalCong (f g : Nat → Z) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,ih (fun i hi => h _ (Nat.lt_trans hi (Nat.lt_succ_self n))),h n (Nat.lt_succ_self _)]

theorem totalAdd (f g : Nat → Z) (n : Nat) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => exact (az _).symm
  | succ n ih => rw [total,ih,total,total,flipAdd]

theorem totalMul (x : Z) (f : Nat → Z) (n : Nat) :
    total (fun i => x*f i) n = x*total f n := by
  induction n with
  | zero => exact (mz _).symm
  | succ n ih => rw [total,ih,total,dist]

theorem totalRight (f : Nat → Z) (x : Z) (n : Nat) :
    total (fun i => f i*x) n = total f n*x := by
  induction n with
  | zero => exact (zm _).symm
  | succ n ih => rw [total,ih,total,distR]

theorem totalNeg (f : Nat → Z) (n : Nat) :
    total (fun i => -(f i)) n = -total f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,ih,total,nd]

theorem totalNum (f : Nat → Nat) (n : Nat) :
    total (fun i => num (f i)) n = num (sumFirst f n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,ih,numAdd,sumFirst]

theorem totalConst (x : Z) (n : Nat) : total (fun _ => x) n = num n*x := by
  induction n with
  | zero => exact (zm _).symm
  | succ n ih => rw [total,ih,← numAdd n 1,distR,om]

theorem exchange (f : Nat → Nat → Z) (n m : Nat) :
    total (fun i => total (f i) m) n =
    total (fun j => total (fun i => f i j) n) m := by
  induction n with
  | zero => exact ((totalConst (num 0) m).trans (mz _)).symm
  | succ n ih =>
    rw [total,ih]
    exact (totalAdd (fun j => total (fun i => f i j) n) (f n) m).symm
#print axioms flipAdd
#print axioms flipMul
#print axioms rot
#print axioms totalCong
#print axioms totalAdd
#print axioms totalMul
#print axioms totalRight
#print axioms totalNeg
#print axioms totalNum
#print axioms totalConst
#print axioms exchange
end SatReview.Gen.Hist.Walsh
