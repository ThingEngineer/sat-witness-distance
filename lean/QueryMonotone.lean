import QueryPolynomial
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
variable {s n t S N T : Nat}
theorem timesOrder {a b : Nat} (h : a ≤ b) (k : Nat) : k*a+1 ≤ k*b+1 :=
  Nat.succ_le_succ (Nat.mul_le_mul_left _ h)

theorem invokeOrder (p : Params) (l : s ≤ S) (v : n ≤ N) (e : t ≤ T) :
    invokeTime p s n t ≤ invokeTime p S N T := by
  have a := ordered l v (countExpr p)
  have b := ordered l v (fuelExpr p)
  have z := timesOrder a.left 2
  have c := Nat.add_le_add (Nat.add_le_add a.right z) (Nat.add_le_add b.right z)
  exact Nat.add_le_add (Nat.add_le_add c (Nat.succ_le_succ l))
    (Nat.add_le_add (batchMono l b.left a.left)
      (Nat.add_le_add (Nat.succ_le_succ e) (Nat.succ_le_succ b.left)))

theorem stageOrder (p : Params) (l : s ≤ S) (v : n ≤ N) (e : t ≤ T) :
    stageTime p s n t ≤ stageTime p S N T := by
  have a := timesOrder l 3
  have z := timesOrder e 2
  have k := ordered l v (needExpr p)
  have f := Nat.add_le_add (Nat.add_le_add z z)
    (Nat.add_le_add (timesOrder v 3) (timesOrder v 2))
  have b := Nat.add_le_add (Nat.add_le_add (Nat.succ_le_succ a) a)
    (Nat.add_le_add (timesOrder l 2) a)
  have u := Nat.add_le_add k.right
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 5 k.left) 0) 5)
  have w := Nat.add_le_add u (Nat.add_le_add_left (invokeOrder p l v e) 2)
  have c := Nat.succ_le_succ l
  exact Nat.add_le_add f (Nat.add_le_add b (Nat.add_le_add w
    (Nat.add_le_add c (Nat.add_le_add c (Nat.succ_le_succ v)))))
#print axioms timesOrder
#print axioms invokeOrder
#print axioms stageOrder
end SatReview.Gen.Hist.VM.Query
