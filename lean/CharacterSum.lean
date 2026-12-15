import BinaryCharacter
namespace SatReview.Gen.Hist.Walsh
open Names
theorem twoValues {r : Nat} (h : r < 2) : r = 0 ∨ r = 1 := by
  cases r with
  | zero => exact Or.inl rfl
  | succ r => exact Or.inr (congrArg Nat.succ
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ h))))

theorem chiStep (k a t : Nat) :
    chi (k+1) a t = if t%2 = 0 then chi k (a/2) (t/2)
      else if a%2 = 0 then chi k (a/2) (t/2) else -chi k (a/2) (t/2) := by
  unfold chi
  rw [character]
  dsimp only
  cases decEq (t%2) 0 with
  | isTrue e => rw [if_pos e,if_pos e]
  | isFalse e =>
    rw [if_neg e,if_neg e]
    cases decEq (a%2) 0 with
    | isTrue u => rw [if_pos u,if_pos u]
    | isFalse u =>
      rw [if_neg u,if_neg u]
      cases character k (a/2) (t/2) with
      | true => rfl
      | false => exact (nn _).symm

theorem signProduct (u v : Z) (a b : Nat) (x : a < 2) (y : b < 2) :
    (if a = 0 then u else -u)*(if b = 0 then v else -v) =
      if (if a = b then 0 else 1) = 0 then u*v else -(u*v) := by
  cases twoValues x with
  | inl e =>
    cases twoValues y with
    | inl g => rw [e,g]; rfl
    | inr g => rw [e,g]; exact mn _ _
  | inr e =>
    cases twoValues y with
    | inl g => rw [e,g]; exact nm _ _
    | inr g =>
      rw [e,g]
      exact (nm _ _).trans ((congrArg Neg.neg (mn u v)).trans (nn _))

theorem chiProduct (k a b t : Nat) :
    chi k a t * chi k b t = chi k (joinCode k a b) t := by
  induction k generalizing a b t with
  | zero => rfl
  | succ k ih =>
    rw [chiStep,chiStep k b,chiStep k (joinCode _ _ _),(joinSplit k a b).left,
      (joinSplit k a b).right,← ih]
    cases decEq (t%2) 0 with
    | isTrue e => rw [if_pos e,if_pos e,if_pos e]
    | isFalse e =>
      rw [if_neg e,if_neg e,if_neg e]
      exact signProduct _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

theorem chiPair (k a r : Nat) :
    total (fun t => chi (k+1) a (r*2+t)) 2 =
      if a%2 = 0 then num 2 * chi k (a/2) r else num 0 := by
  have u (i : Nat) (l : i < 2) := qrAt (i:=r) (x:=r*2+i) (by decide : 0 < 2) l
    (by rw [Nat.mul_comm 2 r])
  rw [total,total,total,za,chiStep,chiStep k a (r*2+1),← (u 0 (by decide)).left,
    ← (u 0 (by decide)).right,← (u 1 (by decide)).left,← (u 1 (by decide)).right,
    if_pos rfl,if_neg (by decide : ¬(1:Nat) = 0)]
  cases decEq (a%2) 0 with
  | isTrue e => rw [if_pos e,if_pos e,two]
  | isFalse e => rw [if_neg e,if_neg e,na]
#print axioms twoValues
#print axioms chiStep
#print axioms signProduct
#print axioms chiProduct
#print axioms chiPair
end SatReview.Gen.Hist.Walsh
