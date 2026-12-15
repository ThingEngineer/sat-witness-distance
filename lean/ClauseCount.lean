import Deterministic
namespace SatReview.Gen.Hist
open Names
variable {n : Nat} {A : Type}

theorem jointLength (xs ys : List A) : (xs ++ ys).length = xs.length+ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => rw [List.cons_append,List.length_cons,ih,List.length_cons,Nat.succ_add]

theorem flippedLength (xs ys : List A) :
    (List.reverseAux xs ys).length = xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    have h : (List.reverseAux (x :: xs) ys).length = xs.length + (x :: ys).length :=
      ih (x :: ys)
    rw [h,List.length_cons,List.length_cons,Nat.succ_add,Nat.add_succ]

theorem cycleBudget (xs : Group n) : (internal xs).length ≤ 2*xs.length := by
  have l : xs.reverse.length = xs.length := flippedLength xs []
  unfold internal
  rw [← l]
  cases xs.reverse with
  | nil => exact Nat.zero_le _
  | cons x xs =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons y ys =>
      have e := circleLength x y (ys ++ [x,y])
      rw [jointLength] at e
      exact Nat.le_of_eq e

theorem collectCount (a : Bins n) (i : Nat) (h : i ≤ a.size) (tail : List (Group n)) :
    ((collect a i h tail).map internal).join.length ≤
      2*sumFirst (fun j => (bucket a j).length) i + (tail.map internal).join.length := by
  induction i generalizing tail with
  | zero => exact Nat.le_add_left _ _
  | succ i ih =>
    let g := a.get ⟨i,h⟩
    have eq : collect a (i+1) h tail =
        collect a i (Nat.le_of_succ_le h) (g :: tail) := rfl
    have same : bucket a i = g := getAt a.data i h []
    rw [eq,sumFirst,Nat.mul_add,Nat.add_assoc,same]
    apply Nat.le_trans (ih (Nat.le_of_succ_le h) (g :: tail))
    rw [List.map,List.join,jointLength]
    exact Nat.add_le_add_left (Nat.add_le_add_right (cycleBudget g) _) _

theorem groupBudget (xs : Bus) (k : Nat) :
    sumFirst (fun j => weigh (byKey j) xs) k ≤ xs.length := by
  induction xs with
  | nil =>
    induction k with
    | zero => exact Nat.le_refl _
    | succ _ ih => exact ih
  | cons x xs ih =>
    have h : sumFirst (fun j => hit j (key x)) k ≤ 1 := by
      rw [hitSum]
      cases Nat.lt_or_ge (key x) k with
      | inl p => rw [if_pos p]; exact Nat.le_refl _
      | inr p => rw [if_neg (fun lt => Nat.not_le_of_gt lt p)]; exact Nat.zero_le _
    have a := Nat.add_le_add h ih
    rw [Nat.add_comm 1] at a
    exact Nat.le_trans (Nat.le_of_eq (addSums (fun j => hit j (key x))
      (fun j => weigh (byKey j) xs) k)) a

theorem countCycles (xs : Bus) : (allCycles xs).length ≤ 2*xs.length := by
  have l := collectCount (groupArray xs) _ (Nat.le_refl _) []
  rw [← collectList] at l
  have e := sumCongr (fun j => (bucket (groupArray xs) j).length)
    (fun j => weigh (byKey j) xs) (groupArray xs).data.length (fun j _ => keyedLength xs j)
  exact Nat.le_trans l (Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.le_of_eq e) (groupBudget xs _)))

theorem countClauses (d : Input) : (formula d).length ≤ 3*(owners d).length := by
  rw [formula,jointLength,externalLength]
  have p := fit (record d).rows (record d).value
  rw [Nat.zero_add] at p
  have q : 2*(record d).rows.length ≤ (owners d).length :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 6)) p
  rw [Nat.mul_comm 3,Nat.mul_succ,Nat.mul_comm _ 2,Nat.add_comm (2*(owners d).length)]
  exact Nat.add_le_add q (countCycles _)
#print axioms jointLength
#print axioms flippedLength
#print axioms cycleBudget
#print axioms collectCount
#print axioms groupBudget
#print axioms countCycles
#print axioms countClauses
end SatReview.Gen.Hist
