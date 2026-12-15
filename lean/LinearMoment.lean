import ColumnMoment
namespace SatReview.Gen.Hist.Walsh
open Names
theorem combineFourth (n a b : Nat) :
    n*square b + n*(3*square a) + 6*(b*(n*a)) ≤ n*(3*square (a+b)) := by
  have p : square (a+b) = (square a+square b)+2*(b*a) := by
    unfold square
    rw [Rank.addProduct,Nat.mul_add,Nat.mul_add b,Nat.add_comm (b*a),swapPair,
      Nat.mul_comm a b,twiceN]
  have u := Nat.mul_le_mul_right (square b) (by decide : 1 ≤ 3)
  rw [Nat.one_mul] at u
  have e : 6*(b*(n*a)) = n*(6*(b*a)) := by
    rw [rotateProduct b n,rotateProduct 6 n]
  rw [e,← Nat.mul_add,← Nat.mul_add,p,Nat.mul_add 3,Nat.mul_add 3,← Rank.reassoc 3 2,
    Nat.add_comm (square b)]
  exact Nat.mul_le_mul_left n (Nat.add_le_add_right (Nat.add_le_add_left u _) _)

variable {X : SignTable} {n d i : Nat}

theorem linearMoments (a : fourWise n d X) (w : Nat → Z) (l : i ≤ d) :
    total (form X w i) n = num 0 ∧
    second n (form X w i) = n*second i w ∧
    fourth n (form X w i) ≤ n*(3*square (second i w)) := by
  induction i with
  | zero =>
    have u : second 0 w = 0 := rfl
    rw [u,Nat.mul_zero]
    have v : square 0 = 0 := rfl
    rw [v,Nat.mul_zero]
    have e := (addConst 0 n).trans (Nat.mul_zero n)
    exact ⟨(totalConst _ _).trans (mz _),e,Nat.le_of_eq e⟩
  | succ i ih =>
    have v := ih (Nat.le_of_succ_le l)
    have q := momentStep a l w
    have e := termMoments X w i n
    have u : second (i+1) w = second i w + energyZ (w i) := rfl
    refine ⟨?_,?_,?_⟩
    · have t := totalAdd (form X w i) (columnTerm X w i) n
      rw [v.left,meanZero (termNeutral a l w).left,az] at t
      exact t
    · rw [q.left,e.left,v.right.left,u,Nat.mul_add,Nat.add_comm]
    · rw [q.right,e.right.left,e.right.right,v.right.left,u]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left v.right.right _) _)
        (combineFourth _ _ _)
#print axioms combineFourth
#print axioms linearMoments
end SatReview.Gen.Hist.Walsh
