import ForgeGrowth
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
theorem foldKeyCap (xs : Bus) (m v : Nat) (h : v ≤ m)
    (u : ∀ i, i < xs.length → key (xs.getD i R) < m) :
    xs.foldl (fun a x => Nat.max a (key x+1)) v ≤ m := by
  induction xs generalizing v with
  | nil => exact h
  | cons x xs ih =>
    have l : key x + 1 ≤ m := u 0 (Nat.zero_lt_succ _)
    have k : Nat.max v (key x+1) ≤ m := by
      have e : Nat.max v (key x+1) = if v ≤ key x+1 then key x+1 else v := rfl
      rw [e]
      cases Nat.decLe v (key x+1) with
      | isTrue t =>
        rw [if_pos t]
        exact l
      | isFalse t =>
        rw [if_neg t]
        exact h
    exact ih _ k (fun i a => u (i+1) (Nat.succ_lt_succ a))

theorem keyCap (x : Wire) (k : Nat) (h : x.id < k) : key x < 2*k := by
  have a : bit x.plain ≤ 1 := by cases x.plain <;> decide
  have b := Nat.mul_le_mul_left 2 (show x.id+1 ≤ k from h)
  rw [Nat.mul_succ] at b
  exact Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add_left a _)) b

theorem keyRange (d : Input) :
    Gen.room (owners d) ≤ 2*(1+(owners d).length) := by
  have h := Nat.le_trans (growth d) (Nat.add_le_add_left (rowCount d) 1)
  apply foldKeyCap _ _ _ (Nat.zero_le _)
  intro i e
  exact keyCap _ _ (Nat.lt_of_lt_of_le (ownerRange d ⟨i,e⟩) h)
#print axioms foldKeyCap
#print axioms keyCap
#print axioms keyRange
end SatReview.Gen.Hist.VM.Forge
