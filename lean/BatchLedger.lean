import BatchPolynomial
namespace SatReview.Gen.Hist.VM
open Names
open Iso Walsh
def scaleLimit (q : Chance) (s : Nat) := sourceCap q (maxVars s) (maxClauses s s)

def voteBase (q : Chance) {e : Nat} (f : CNF (e+1)) :=
  instanceFor f (dimension (e+1) f.length) (sideLength q)

theorem baseLimit (q : Chance) {n e : Nat} (g : CNF n) (f : CNF (e+1)) (j : Nat) (l : j ≤ n+1)
    (v : e+1 = vars n j) (b : f.length = clauses n g.length j) :
    votingScale q (voteBase q f) ≤ scaleLimit q (putCNF g []).length := by
  have r := envelope (declaredBound g []) (Nat.le_trans (Nat.le_add_left _ _) (inputMinimum g)) l
  have u : votingScale q (voteBase q f) ≤ sourceCap q (e+1) f.length := sizeBound q f _ _
  exact Nat.le_trans u (capOrder q (Nat.le_trans (Nat.le_of_eq v) r.left)
    (Nat.le_trans (Nat.le_of_eq b) r.right))

def batchBill (p : Chance) (m : Program) (base : Input) (x : HistoryState) :=
  let d := atStage base x
  batchTime (restrictedPacket d).length (queryTape m d) (sampleSize p (stageCap p base))

theorem sumCeiling {a K : Nat} (f : Nat → Nat) (l : ∀ i, i < a → f i ≤ K) :
    sumFirst f a ≤ K*a := by
  induction a with
  | zero => exact Nat.le_refl _
  | succ a ih =>
    rw [sumFirst,Nat.mul_succ]
    exact Nat.add_le_add (ih (fun i h => l i (Nat.lt_trans h (Nat.lt_succ_self _)))) (l a (Nat.lt_succ_self _))

theorem singleLedger {q : Chance} {base : Input} {D : Nat} (m : Program)
    (l : votingScale q base ≤ D) (u : Nat) (e : u ≤ stageCap q base) (x : Nat → HistoryState)
    (a : ∀ i, i < u → shrinking q base (x i)) :
    sumFirst (fun i => batchBill q m base (x i)) u ≤ batchCap q m D * D :=
  Nat.le_trans (sumCeiling _ (fun i h => stageBound m l (a i h)))
    (Nat.mul_le_mul_left _ (Nat.le_trans e (Nat.le_trans (fitsScale _ _).stages l)))
#print axioms baseLimit
#print axioms sumCeiling
#print axioms singleLedger
end SatReview.Gen.Hist.VM
