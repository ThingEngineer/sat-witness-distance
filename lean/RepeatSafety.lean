import RepeatMarks
namespace SatReview.Gen.Hist
open Names
variable {u v t n : Nat} {f : Bits → Bool} {E : Bits → Prop}

def eligible (u v n t : Nat) (f : Bits → Bool) (b : Bits) :=
  decide ((v+1)*n ≤ u*markCount t f n b)

theorem eligibleCost (u v n t : Nat) (f : Bits → Bool) (b : Bits) :
    square n * bit (eligible u v n t f b) ≤ excessSq u v n (markCount t f n b) := by
  unfold eligible
  cases Decidable.em ((v+1)*n ≤ u*markCount t f n b) with
  | inl h =>
    rw [decide_eq_true h,show bit true = 1 from rfl,Nat.mul_one]
    rw [Nat.succ_mul] at h
    exact squareLe (plusCancel (Nat.le_trans h (addExcess _ _)))
  | inr h =>
    rw [decide_eq_false h,show bit false = 0 from rfl,Nat.mul_zero]
    exact Nat.zero_le _

theorem repeatedError (h : v ≤ u)
    (r : u*coinTotal t (fun b => bit (f b)) ≤ v*tapes t) (pos : 0 < n) :
    n * coinTotal (n*t) (fun b => bit (eligible u v n t f b)) ≤
      square u * tapes (n*t) := by
  have a := coinMono (n*t) _ _ (fun b _ => eligibleCost u v n t f b)
  rw [coinScale] at a
  have z := Nat.le_trans a (manyStep h r n)
  unfold square at z
  rw [Rank.reassoc n n,Rank.reassoc n (u*u)] at z
  exact Nat.le_of_mul_le_mul_left z pos

def sampleSize (p : Chance) (A : Nat) := 16*A*square (markScale p)
def stageMark (p : Chance) (A t : Nat) :=
  eligible (markScale p) (markMean p) (sampleSize p A) t

theorem markPos (p : Chance) : 0 < markScale p :=
  Nat.mul_pos (by decide) (Nat.lt_of_le_of_lt (Nat.zero_le _) p.belowOne)

theorem markOrder (p : Chance) : markMean p ≤ markScale p :=
  Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem stageRisk (p : Chance) {A : Nat} (pos : 0 < A) (good : AtLeast p.num p.den t E)
    (safe : ∀ b : Bits, b.length = t → E b → f b = false) :
    (16*A)*coinTotal (sampleSize p A*t) (fun b => bit (stageMark p A t f b)) ≤
      tapes (sampleSize p A*t) := by
  have a : 0 < square (markScale p) := Nat.mul_pos (markPos p) (markPos p)
  have n : 0 < sampleSize p A := Nat.mul_pos (Nat.mul_pos (by decide) pos) a
  have l := repeatedError (markOrder p) (rateCap p f good safe) n
  have y (x : Nat) : sampleSize p A * x = square (markScale p) * (16*A*x) := by
    unfold sampleSize
    rw [Nat.mul_comm (16*A),Rank.reassoc]
  rw [y] at l
  exact Nat.le_of_mul_le_mul_left l a
#print axioms eligibleCost
#print axioms repeatedError
#print axioms markPos
#print axioms markOrder
#print axioms stageRisk
end SatReview.Gen.Hist
