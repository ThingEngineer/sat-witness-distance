import IsolationSize
namespace SatReview.Gen.Hist.Iso
open Names
open Walsh
variable {n s : Nat}
def recoveryCap (q : Chance) (m : Program) (s : Nat) :=
  stageFactor q m * sourceCap q (maxVars s) (maxClauses s s) ^ (1+stagePower m)
def attemptCap (q : Chance) (m : Program) (s : Nat) :=
  (s+1)*(s+1) + recoveryCap q m s
def tapeCap (q : Chance) (m : Program) (s : Nat) :=
  (attemptCap q m s * (s+1))*16

theorem envelope {j c : Nat} (a : n ≤ s) (b : c ≤ s) (l : j ≤ n+1) :
    vars n j ≤ maxVars s ∧ clauses n c j ≤ maxClauses s s := by
  have e := Nat.succ_le_succ a
  have u := Nat.le_trans l e
  rw [variables]
  exact ⟨Nat.add_le_add a (Nat.mul_le_mul e u),Nat.add_le_add b
    (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 4 a) 2) u)⟩

theorem trialCost (q : Chance) (m : Program) (g : CNF n) (a : n ≤ s) (b : g.length ≤ s)
    (j : Nat) (l : j ≤ n+1) : (trial q m g j).cost ≤ attemptCap q m s := by
  have u := envelope a b l
  have v := liftBoundAt (freshBound q m g j) (capOrder q u.left u.right)
  have h : hashBits n j ≤ (s+1)*(s+1) := by
    rw [hashLength]
    exact Nat.mul_le_mul (Nat.succ_le_succ a) (Nat.le_trans l (Nat.succ_le_succ a))
  exact Nat.add_le_add h v

theorem seriesCost (q : Chance) (m : Program) (g : CNF n) (a : n ≤ s) (b : g.length ≤ s)
    (j : Nat) (l : j ≤ n+1) : (series q m g j).cost ≤ attemptCap q m s * j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add (trialCost q m g a b _ l) (ih (Nat.le_of_succ_le l))

theorem searchCost (q : Chance) (m : Program) (g : CNF n) :
    (search q m g).cost ≤ tapeCap q m (putCNF g []).length := by
  have a := declaredBound g []
  have b : g.length ≤ (putCNF g []).length :=
    Nat.le_trans (Nat.le_add_left _ _) (inputMinimum g)
  have u := seriesCost q m g a b (n+1) (Nat.le_refl _)
  rw [search,repeatCost]
  exact Nat.mul_le_mul_right 16 (Nat.le_trans u (Nat.mul_le_mul_left _ (Nat.succ_le_succ a)))
#print axioms envelope
#print axioms trialCost
#print axioms seriesCost
#print axioms searchCost
end SatReview.Gen.Hist.Iso
