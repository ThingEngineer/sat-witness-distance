import RetryLaw
namespace SatReview.Gen.Hist.Iso
open Names
variable {n : Nat} {q : Chance} {m : Program} {g : CNF n}
def series (q : Chance) (m : Program) (g : CNF n) : Nat → Attempt n
  | 0 => blank n
  | k+1 => retry (trial q m g (k+1)) (series q m g k)

theorem seriesSafe (q : Chance) (m : Program) (g : CNF n) (k : Nat) :
    safe g (series q m g k) := by
  induction k with
  | zero => exact blankSafe _
  | succ k ih => exact retrySafe (trialSafe _ _ _ _) ih

theorem seriesRisk {j : Nat} (p : 0 < j) (r : lowRisk (trial q m g j)) (k : Nat) (l : j ≤ k) :
    lowRisk (series q m g k) := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le p l))
  | succ k ih =>
    cases Nat.lt_or_ge j (k+1) with
    | inl v => exact rightSafeRate _ (ih (Nat.le_of_lt_succ v))
    | inr v =>
      rw [Nat.le_antisymm l v] at r
      exact leftSafeRate r _

theorem sweepRisk (ok : trusted q m) (w : Width g) (h : Has g) :
    lowRisk (series q m g (n+1)) := by
  cases goodTrial ok w h with
  | intro j v => exact seriesRisk v.left (failRate v.right.right) _ v.right.left

def repeatRun (a : Attempt n) : Nat → Attempt n
  | 0 => blank n
  | k+1 => retry a (repeatRun a k)

theorem repeatSafe {a : Attempt n} (s : safe g a) (k : Nat) : safe g (repeatRun a k) := by
  induction k with
  | zero => exact blankSafe _
  | succ k ih => exact retrySafe s ih

theorem repeatRisk {a : Attempt n} (h : lowRisk a) (k : Nat) :
    128^k * misses (repeatRun a k) ≤ 113^k * tapes (repeatRun a k).cost := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [repeatRun,retryProduct,retryTapes,Nat.pow_succ,Nat.pow_succ,Nat.mul_comm (128^k),
      Nat.mul_comm (113^k),mulPair,mulPair 113]
    exact Nat.mul_le_mul h ih

theorem repeatCost (a : Attempt n) (k : Nat) :
    (repeatRun a k).cost = a.cost*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,← ih,Nat.add_comm]
    rfl
#print axioms seriesSafe
#print axioms seriesRisk
#print axioms sweepRisk
#print axioms repeatSafe
#print axioms repeatRisk
#print axioms repeatCost
end SatReview.Gen.Hist.Iso
