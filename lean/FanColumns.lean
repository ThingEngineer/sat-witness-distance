import FanTree
namespace SatReview.Gen

theorem maskUses (xs : Signals) (f : Nat → Bool) (j k : Nat) (nz : 0 < k) :
    uses k (masked xs f j) ≤ uses k xs := by
  induction xs generalizing j with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [maskedCons,uses,uses]
    apply Nat.add_le_add _ (ih _)
    cases f j with
    | true => exact Nat.le_refl _
    | false =>
      have e : hit k (inv root).id = 0 := noHit k 0 (fun u => Nat.lt_irrefl _ (u ▸ nz))
      exact Nat.le_trans (Nat.le_of_eq e) (Nat.zero_le _)

theorem columnsPay (k i r : Nat) (xs : Signals) (data : Nat → Nat) (js : List Nat)
    (nz : 0 < k) (pos : 0 < i) (start : early xs i) (size : xs.length = 2^r) :
    let p := eachA (column r xs data) js i
    occ k p.rows + 4 * uses k p.value + paid k i ≤
      (4 * uses k xs)*js.length + paid k p.next := by
  induction js generalizing i with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    let c := column r xs data j i
    let col := masked xs (fun m => digit (data m) j) 0
    let rest := eachA (column r xs data) js c.next
    have e := maskBounds xs (fun m => digit (data m) j) 0 i start pos
    have step : occ k c.rows + 4 * hit k c.value.id + paid k i ≤
        4 * uses k xs + paid k c.next := by
      have q := treePay k i false r col nz pos e.left (e.right.trans size)
      exact Nat.le_trans q (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (maskUses xs _ _ k nz)) _)
    have g := (columnLayer r xs data j i pos start size).grows
    have total := inParallel _ _ _ _ _ _ _ _ _ step
      (ih c.next (Nat.lt_of_lt_of_le pos g) (earlier xs start g))
    have h : occ k (c.rows ++ (rest.rows ++ [])) + 4 * uses k (c.value :: rest.value) + paid k i ≤
        (4*uses k xs)*(j :: js).length + paid k rest.next := by
      rw [occJoin,occNil,uses,Nat.mul_add,List.length_cons,Nat.mul_succ,Nat.add_comm (_*js.length)]
      exact total
    exact h

theorem freshPay (k i : Nat) (js : List Nat) (nz : 0 < k) :
    let p := eachA (fun _ : Nat => special) js i
    occ k p.rows + 6*uses k p.value + paid k i ≤ 0 + paid k p.next := by
  induction js generalizing i with
  | nil => exact Nat.le_refl _
  | cons _ js ih =>
    let p := eachA (fun _ : Nat => special) js (i+1)
    have one : occ k (special i).rows + 6*hit k i + paid k i ≤ 0 + paid k (i+1) := by
      rw [incidenceFee k i nz,paidStep,Nat.zero_add,← Rank.addProduct]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide)) _
    have h := inParallel _ _ _ _ _ _ _ _ _ one (ih (i+1))
    have step : occ k ((special i).rows ++ (p.rows ++ [])) + 6*uses k (aux i :: p.value) +
        paid k i ≤ 0 + paid k p.next := by
      rw [occJoin,occNil,uses,Nat.mul_add]
      exact h
    exact step

theorem leafAtMost (k i : Nat) (js : List Nat) :
    let p := eachA (fun _ : Nat => special) js i
    uses k p.value ≤ 1 ∧ (k < i → uses k p.value = 0) := by
  induction js generalizing i with
  | nil => exact ⟨Nat.zero_le _,fun _ => rfl⟩
  | cons j js ih =>
    let p := eachA (fun _ : Nat => special) js (i+1)
    have t := ih (i+1)
    have bound : hit k i + uses k p.value ≤ 1 := by
      cases Decidable.em (i=k) with
      | inl e =>
        have lt : k < i+1 := by rw [← e]; exact Nat.lt_succ_self _
        have z : uses k p.value = 0 := t.right lt
        rw [z,Nat.add_zero,e,yesHit]
        exact Nat.le_refl _
      | inr e => rw [noHit k i e,Nat.zero_add]; exact t.left
    refine ⟨bound,?_⟩
    intro lt
    have z : uses k p.value = 0 := t.right (Nat.lt_trans lt (Nat.lt_succ_self _))
    have e : hit k i + uses k p.value = 0 := by
      rw [noHit k i (fun u => Nat.lt_irrefl _ (u ▸ lt)),z]
    exact e

#print axioms maskUses
#print axioms columnsPay
#print axioms freshPay
#print axioms leafAtMost
end SatReview.Gen

