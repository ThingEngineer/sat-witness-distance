import SingleHit
namespace SatReview.Gen.Hist
open Names
theorem powerTimes (a b n : Nat) : (a*b)^n = a^n*b^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ,Nat.pow_succ a,Nat.pow_succ b,ih,mulPair]

theorem powerRepeat (a n k : Nat) : (a^n)^k = a^(n*k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ,ih,Nat.mul_succ,powerSum]

theorem powerPositive {a : Nat} (h : 0 < a) (k : Nat) : 0 < a^k := by
  induction k with
  | zero => exact Nat.zero_lt_succ _
  | succ k ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih h

def productSeq {α : Type} (f : α → Nat) : Nat → (Nat → α) → Nat
  | 0, _ => 1
  | n+1, v => f (v 0) * productSeq f n (fun j => v (j+1))

theorem productAverage {α : Type} (μ : CountSpace α) (b : α) (f : α → Nat) (n : Nat) :
    (repeatCount μ b n).total (productSeq f n) = (μ.total f)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let ν := repeatCount μ b n
    have h (a : α) : ν.total (fun v => productSeq f (n+1) (pushSeq a v)) = (μ.total f)^n*f a :=
      (totalScale ν (f a) (productSeq f n)).trans
        ((congrArg (fun u => f a*u) ih).trans (Nat.mul_comm _ _))
    rw [Nat.pow_succ]
    exact (totalEq μ _ _ h).trans (totalScale μ _ f)

def goodRows (w : Coeff) (d n : Nat) (u : Draw) :=
  sumFirst (fun i => isHit (coeffSize d w) (rowGap w d u i)) n

theorem hitCost (W a : Nat) : 2^(isHit W a)*bonus W a = 2 := by
  unfold isHit bonus
  cases Nat.lt_or_ge (4*square a) W with
  | inl l => rw [if_neg (Nat.not_le_of_gt l),if_neg (Nat.not_le_of_gt l)]; rfl
  | inr l => rw [if_pos l,if_pos l]; rfl

theorem bonusCount (w : Coeff) (d n : Nat) (u : Draw) :
    2^(goodRows w d n u) * productSeq (rowBonus w d) n u = 2^n := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    let v : Draw := fun j => u (j+1)
    have e : goodRows w d (n+1) u =
        isHit (coeffSize d w) (rowGap w d u 0) + goodRows w d n v :=
      shiftSum (fun i => isHit (coeffSize d w) (rowGap w d u i)) n
    have b : 2^(isHit (coeffSize d w) (rowGap w d u 0))*rowBonus w d (u 0) =
        2 := hitCost _ _
    rw [e,powerSum,productSeq,mulPair,b,Nat.pow_succ,Nat.mul_comm _ 2]
    exact congrArg (fun a => 2*a) (ih v)

#print axioms powerTimes
#print axioms powerRepeat
#print axioms powerPositive
#print axioms productAverage
#print axioms hitCost
#print axioms bonusCount
end SatReview.Gen.Hist
