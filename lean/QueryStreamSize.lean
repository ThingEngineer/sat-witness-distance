import QueryHistorySize
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
theorem tickLen (i : Nat) (z : Bits) : (ticks i z).length = i+z.length := by
  induction i with
  | zero => exact (Nat.zero_add _).symm
  | succ i ih => rw [ticks,List.length_cons,ih,Nat.succ_add]

theorem fieldsFit {n : Nat} (c : Clause n) (t z : Bits) (e : t.length ≤ z.length) :
    (fields c t).length ≤ (putList putLit c z).length := by
  induction c with
  | nil => exact Nat.le_trans e (Nat.le_succ _)
  | cons x c ih =>
    rw [fields,field,tickLen,List.length_cons,List.length_cons,
      putList,List.length_cons,putLit,unarySize,List.length_cons,Nat.succ_add]
    rw [Nat.add_succ,Nat.add_succ,Nat.add_succ]
    exact Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.add_le_add_left ih _))) (Nat.le_succ _)

theorem streamFit {n : Nat} (g : CNF n) : (stream g).length ≤ (body g []).length := by
  induction g with
  | nil => exact Nat.zero_le _
  | cons c g ih =>
    exact Nat.le_trans (fieldsFit c _ _ ih) (Nat.le_succ _)

def rowMass (a : RowsIn) := a.data.length+a.positions+a.triples
theorem rowsFit {n : Nat} (g : CNF n) : rowMass (rowsOf g) ≤ 3*(putCNF g []).length := by
  have a := declaredBound g []
  have b := Nat.le_trans (Nat.le_add_left _ (n+2)) (inputMinimum g)
  have z : (stream g).length ≤ (putCNF g []).length := by
    rw [putCNF,unarySize]
    exact Nat.le_trans (streamFit g) (Nat.le_add_left _ _)
  have e := Nat.add_le_add (Nat.add_le_add z a) b
  rw [Nat.mul_comm,Nat.mul_succ,Nat.mul_succ _ 1,Nat.mul_one]
  exact e
#print axioms tickLen
#print axioms fieldsFit
#print axioms streamFit
#print axioms rowsFit
end SatReview.Gen.Hist.VM.Query
