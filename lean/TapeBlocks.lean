import RepeatSafety
namespace SatReview.Gen.Hist
open Names
variable {k t n : Nat}

def failures (t : Nat) (f : Bits → Bool) := coinTotal t (fun b => bit (!f b))
theorem totalTapes (t : Nat) (f : Bits → Bool) :
    coinTotal t (fun b => bit (f b)) + failures t f = tapes t := by
  unfold failures
  rw [← coinAdd]
  have h := coinEq t (fun b => bit (f b) + bit (!f b)) (fun _ => 1)
    (by intro b _; dsimp only; cases f b <;> rfl)
  rw [h,coinConst,Nat.one_mul]

theorem maxCount (t : Nat) (f : Bits → Bool) : coinTotal t (fun b => bit (f b)) ≤ tapes t :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (totalTapes _ _))

theorem cutPrefix {a b : Bits} (h : t ≤ a.length) :
    (a ++ b).take t = a.take t := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    cases a with
    | nil => exact False.elim (Nat.not_lt_zero _ h)
    | cons c a => exact congrArg (List.cons c) (ih (a:=a) (Nat.le_of_succ_le_succ h))

theorem exactTake (a : Bits) : a.take a.length = a :=
  by induction a with
     | nil => rfl
     | cons c a ih => exact congrArg (List.cons c) ih

theorem firstBits (a b : Bits) (h : a.length = t) : (a ++ b).take t = a := (tapeParts a b _ h).left

theorem coinPadding (h : t ≤ n) (g : Bits → Nat) :
    coinTotal n (fun b => g (b.take t)) = coinTotal t g * tapes (n-t) := by
  cases Nat.le.dest h with
  | intro k e =>
    rw [← e,Rank.subtractPrefix,coinSplit]
    have a := coinEq t (fun x => coinTotal k (fun y => g ((x ++ y).take t)))
      (fun x => tapes k * g x) (by
        intro x l
        dsimp only
        rw [coinEq k (fun y => g ((x ++ y).take t)) (fun _ => g x) (by intro y _; dsimp only; rw [firstBits x y l]),coinConst,Nat.mul_comm])
    rw [a,coinScale,Nat.mul_comm]

theorem padRisk (h : t ≤ n) (f : Bits → Bool)
    (l : k * coinTotal t (fun b => bit (f b)) ≤ tapes t) :
    k * coinTotal n (fun b => bit (f (b.take t))) ≤ tapes n := by
  rw [coinPadding h (fun b => bit (f b)),← Rank.reassoc]
  apply Nat.le_trans (Nat.mul_le_mul_right _ l)
  rw [← tapeMul,widthSplit h]
  exact Nat.le_refl _
#print axioms totalTapes
#print axioms maxCount
#print axioms cutPrefix
#print axioms exactTake
#print axioms firstBits
#print axioms coinPadding
#print axioms padRisk
end SatReview.Gen.Hist
