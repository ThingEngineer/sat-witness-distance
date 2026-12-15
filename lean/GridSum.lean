import Balanced
namespace SatReview.Gen.Hist
open Names
theorem addSums (f g : Nat → Nat) (n : Nat) :
    sumFirst (fun i => f i + g i) n = sumFirst f n + sumFirst g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumFirst,ih,sumFirst,sumFirst,swapPair]

theorem addConst (k n : Nat) : sumFirst (fun _ => k) n = n*k := by
  induction n with
  | zero => exact (Nat.zero_mul _).symm
  | succ n ih => rw [sumFirst,ih,Nat.succ_mul]

theorem scaleSum (f : Nat → Nat) (d n : Nat) :
    sumFirst (fun i => d*f i) n = d*sumFirst f n := by
  induction n with
  | zero => exact (Nat.mul_zero _).symm
  | succ n ih => rw [sumFirst,ih,sumFirst,Nat.mul_add]

theorem breakSum (f : Nat → Nat) (x y : Nat) :
    sumFirst f (x+y) = sumFirst f x + sumFirst (fun i => f (x+i)) y := by
  induction y with
  | zero => rfl
  | succ y ih => rw [Nat.add_succ,sumFirst,ih,Nat.add_assoc,sumFirst]

theorem gridSum (f : Nat → Nat) (m n : Nat) :
    sumFirst f (m*n) = sumFirst (fun i => sumFirst (fun j => f (i*n+j)) n) m := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih => rw [Nat.succ_mul,breakSum,ih,sumFirst]

theorem quotientSum (f : Nat → Nat → Nat) (m n : Nat) (pos : 0 < n) :
    sumFirst (fun i => f (i/n) (i%n)) (m*n) = sumFirst (fun i => sumFirst (f i) n) m := by
  rw [gridSum]
  apply sumCongr
  intro i _
  apply sumCongr
  intro j hj
  have e := qrAt (i:=i) (x:=i*n+j) pos hj (by rw [Nat.mul_comm n i])
  rw [← e.left,← e.right]

theorem transpose (f : Nat → Nat → Nat) (m n : Nat) :
    sumFirst (fun i => sumFirst (f i) n) m =
    sumFirst (fun j => sumFirst (fun i => f i j) m) n := by
  induction n with
  | zero => exact (addConst 0 m).trans (Nat.mul_zero _)
  | succ n ih =>
    rw [sumFirst,← ih,← addSums]
    exact sumCongr _ _ _ (fun _ _ => rfl)

#print axioms addSums
#print axioms addConst
#print axioms scaleSum
#print axioms breakSum
#print axioms gridSum
#print axioms quotientSum
#print axioms transpose
end SatReview.Gen.Hist
