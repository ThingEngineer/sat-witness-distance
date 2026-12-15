import ConditionalSearch
namespace SatReview.Gen.Hist
open Names
variable {i j k l : Nat} {S : Zone} {us vs : Signals} {rs ss : Rows}
def avoid (k : Nat) : Zone := fun x _ => x ≠ k

theorem occFree (a : InScope S i rs)
    (h : ∀ x t, Under S i x t → x ≠ k) : occ k rs = 0 := by
  induction rs with
  | nil => rfl
  | cons c cs ih =>
    rw [occ,ih a.right,chargeRow,noHit _ _ (h _ _ a.left.left),
      noHit _ _ (h _ _ a.left.right.left),noHit _ _ (h _ _ a.left.right.right)]

theorem usesJoin (k : Nat) (xs ys : Signals) :
    uses k (xs ++ ys) = uses k xs + uses k ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => rw [List.cons_append,uses,uses,ih,← Nat.add_assoc]

theorem missScope {α : Type} [View α] {a : α} (h : InScope allNames i a)
    (ik : i ≤ k) (ij : i ≤ j) : InScope (avoid k) j a :=
  View.move (S:=Under allNames i) (T:=Under (avoid k) j)
    (fun _ _ u => ⟨Nat.lt_of_lt_of_le u.left ij,Nat.ne_of_lt (Nat.lt_of_lt_of_le u.left ik)⟩) h

theorem missFree (p : 0 < i) (ik : i ≤ k) (kj : k < j) : Free (avoid k) false j :=
  ⟨⟨Nat.lt_trans (Nat.lt_of_lt_of_le p ik) kj,Nat.ne_of_lt (Nat.lt_of_lt_of_le p ik)⟩,
   fun _ h => Ne.symm (Nat.ne_of_lt (Nat.lt_of_lt_of_le kj h))⟩

-- Every listed label is fresh, occurs once in the returned list,
-- and has precisely six occurrences throughout these rows.
def Six (i j : Nat) (rs : Rows) (ts : Signals) :=
  ∀ k, uses k ts ≠ 0 → i ≤ k ∧ k < j ∧ uses k ts = 1 ∧ occ k rs = 6

theorem sixNil (i : Nat) : Six i i [] [] := fun _ no => False.elim (no rfl)

theorem sixPrefix (h : Six j l ss vs) (ij : i ≤ j) (a : InScope S j rs) :
    Six i l (rs ++ ss) vs := by
  intro k ne
  have t := h k ne
  refine ⟨Nat.le_trans ij t.left,t.right.left,t.right.right.left,?_⟩
  rw [occJoin,occFree a (fun _ _ e => Nat.ne_of_lt (Nat.lt_of_lt_of_le e.left t.left)),
    Nat.zero_add,t.right.right.right]

theorem sixJoin (h : Six i j rs us) (g : Six j l ss vs) (ij : i ≤ j) (jl : j ≤ l)
    (a : InScope S j rs) (silent : ∀ k, i ≤ k → k < j → occ k ss = 0) :
    Six i l (rs ++ ss) (us ++ vs) := by
  intro k
  rw [usesJoin,occJoin]
  intro ne
  cases Nat.lt_or_ge k j with
  | inl lt =>
    have v : uses k vs = 0 := by
      cases decEq (uses k vs) 0 with
      | isTrue z => exact z
      | isFalse n => exact False.elim (Nat.not_le_of_gt lt (g k n).left)
    rw [v,Nat.add_zero] at ne
    have t := h k ne
    rw [v,silent k t.left lt,Nat.add_zero,Nat.add_zero]
    exact ⟨t.left,Nat.lt_of_lt_of_le lt jl,t.right.right⟩
  | inr ge =>
    have u : uses k us = 0 := by
      cases decEq (uses k us) 0 with
      | isTrue z => exact z
      | isFalse n => exact False.elim (Nat.not_le_of_gt (h k n).right.left ge)
    rw [u,Nat.zero_add] at ne
    have t := g k ne
    rw [u,occFree a (fun _ _ e => Nat.ne_of_lt (Nat.lt_of_lt_of_le e.left ge)),Nat.zero_add,Nat.zero_add]
    exact ⟨Nat.le_trans ij ge,t.right⟩

#print axioms occFree
#print axioms usesJoin
#print axioms missScope
#print axioms missFree
#print axioms sixNil
#print axioms sixPrefix
#print axioms sixJoin
end SatReview.Gen.Hist
