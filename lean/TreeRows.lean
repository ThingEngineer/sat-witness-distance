import RowBudget
namespace SatReview.Gen.Hist
open Names
variable {r i : Nat}

theorem levelRows (sel : Bool) (xs : Signals) (i : Nat) :
    (level sel xs i).rows.length + 9*(level sel xs i).value.length ≤ 9*xs.length := by
  have h (n : Nat) (ys : Signals) (e : ys.length ≤ n) (j : Nat) :
      (level sel ys j).rows.length + 9*(level sel ys j).value.length ≤ 9*ys.length := by
    induction n generalizing ys j with
    | zero =>
      cases ys with
      | nil => exact Nat.le_refl _
      | cons _ _ => exact False.elim (Nat.not_succ_le_zero _ e)
    | succ n ih =>
      cases ys with
      | nil => exact Nat.le_refl _
      | cons x ys =>
        cases ys with
        | nil => exact Nat.le_refl 9
        | cons y zs =>
          let c := couple sel x y j
          let p := level sel zs c.next
          have l : c.rows.length ≤ 9 := by
            cases sel
            · exact (show 7 ≤ 9 from by decide)
            · exact Nat.le_refl 9
          have u : p.rows.length + 9*p.value.length ≤ 9*zs.length :=
            ih zs (Nat.le_of_succ_le (Nat.le_of_succ_le_succ e)) _
          have g : (level sel (x::y::zs) j).rows.length = c.rows.length+p.rows.length := by
            have a : (level sel (x::y::zs) j).rows = c.rows ++ (p.rows ++ []) := rfl
            rw [a,rowLen,rowLen]
            rfl
          have v : (level sel (x::y::zs) j).value.length = p.value.length+1 := rfl
          rw [g,v,List.length_cons,List.length_cons,Nat.mul_succ 9 p.value.length,
            Nat.mul_succ 9 zs.length.succ,Nat.mul_succ 9 zs.length,
            ← Nat.add_assoc,Nat.add_assoc c.rows.length,Nat.add_comm (9*zs.length)]
          exact Nat.add_le_add_right (Nat.add_le_add l u) _
  exact h xs.length xs (Nat.le_refl _) i

theorem treeRows (r : Nat) (sel : Bool) (xs : Signals) :
    boundedRows (tree r sel xs) (9*xs.length) := by
  intro i
  let p := fun k => steps (k:=0) (fun _ => level sel) xs k i
  have h (k : Nat) : (p k).rows.length + 9*(p k).value.length ≤ 9*xs.length := by
    induction k with
    | zero => exact Nat.le_of_eq (Nat.zero_add _)
    | succ k ih =>
      let a := level sel (p k).value (p k).next
      have e : (p (k+1)).rows.length = (p k).rows.length + a.rows.length := rowLen _ _
      rw [e,Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add_left (levelRows sel _ _) _) ih
  have e : (tree r sel xs i).rows.length = (p r).rows.length + 0 := rowLen _ []
  rw [e]
  exact Nat.le_trans (Nat.le_add_right _ _) (h r)

#print axioms levelRows
#print axioms treeRows
end SatReview.Gen.Hist
