import AmplifiedIsolation
namespace SatReview.Gen.Hist.Iso
open Names
open Walsh
variable {d e n m c h : Nat}
theorem rowOrder (l : d ≤ e) : rowCap d ≤ rowCap e :=
  Nat.mul_le_mul_left _ (triplesMono (Nat.succ_le_succ l))

theorem axisOrder (l : d ≤ e) : axisCap d ≤ axisCap e :=
  Nat.add_le_add (Nat.add_le_add l (Nat.mul_le_mul
    (Nat.add_le_add (Nat.mul_le_mul_left _ (rowOrder l)) (Nat.mul_le_mul_left _ l))
    (rowOrder l))) (Nat.add_le_add_left (Nat.mul_le_mul_left _ l) _)

theorem pairOrder (l : d ≤ e) : pairCap d ≤ pairCap e :=
  Nat.add_le_add (axisOrder l) (Nat.add_le_add (axisOrder l) (Nat.mul_le_mul_left _ (Nat.mul_le_mul l l)))

theorem periodOrder (l : d ≤ e) (L : Nat) : periodCap d L ≤ periodCap e L :=
  Nat.mul_le_mul_right 2 (powBaseLe (squareLe (rowOrder l)) (square L))

theorem sizeOrder (q : Chance) (L : Nat) (a : n ≤ m) (b : c ≤ h) (l : d ≤ e) :
    sizeCap q n c d L ≤ sizeCap q m h e L := by
  have p := periodOrder l L
  exact Nat.add_le_add (Nat.add_le_add_right a 2) (Nat.add_le_add p (Nat.add_le_add b
    (Nat.add_le_add p (Nat.add_le_add (Nat.mul_le_mul_right _ a)
      (Nat.add_le_add (Nat.mul_le_mul_right _ (pairOrder l))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul l l)))))))

theorem capOrder (q : Chance) (a : n ≤ m) (b : c ≤ h) :
    sourceCap q n c ≤ sourceCap q m h :=
  sizeOrder q _ a b (powBaseLe (Nat.add_le_add (Nat.add_le_add_right a 2) b) 8)

def maxVars (n : Nat) := n+(n+1)*(n+1)
def maxClauses (n c : Nat) := c+(4*n+2)*(n+1)

theorem variablesBound {j : Nat} (l : j ≤ n+1) : vars n j ≤ maxVars n := by
  rw [variables]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ l) _

theorem clausesBound {j : Nat} (c : Nat) (l : j ≤ n+1) : clauses n c j ≤ maxClauses n c :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ l) _
#print axioms rowOrder
#print axioms axisOrder
#print axioms pairOrder
#print axioms periodOrder
#print axioms sizeOrder
#print axioms capOrder
#print axioms variablesBound
#print axioms clausesBound
end SatReview.Gen.Hist.Iso
