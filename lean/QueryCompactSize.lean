import QueryBinaryRows
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
theorem highLength (ds t : Bits) : (high ds t).length = 2*ds.length+t.length := by
  induction ds generalizing t with
  | nil => exact (Nat.zero_add _).symm
  | cons v ds ih =>
    rw [high,ih,List.length_cons,List.length_cons,List.length_cons,Nat.mul_succ,
      Nat.add_assoc,Nat.add_comm 2]

theorem fieldSize (i : Nat) (v : Bool) (t : Bits) :
    (compactField i v t).length = 2*(digits i i).length + 2 + t.length := by
  rw [compactField,List.length_cons,highLength,List.length_cons,Nat.add_assoc,
    Nat.add_comm 2]
  rw [← Nat.add_assoc]
  rfl

theorem compactLimit {n k : Nat} (g : CNF n) (a : trueTriples g) (l : n ≤ 2^k) (t : Bits) :
    (compactList g t).length ≤ t.length + (2*k+2)*3*g.length := by
  have u (x : Lit n) (b : Bits) : (compactField x.idx.val x.sign b).length ≤ b.length+(2*k+2) := by
    rw [fieldSize,Nat.add_comm b.length]
    exact Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (bitsBound (Nat.lt_of_lt_of_le x.idx.isLt l) _)) _) _
  induction g generalizing t with
  | nil => exact Nat.le_refl _
  | cons c g ih =>
    have z := ih (fun x h => a x (List.Mem.tail _ h))
    cases a c (List.Mem.head _) with
    | intro x p => cases p with
      | intro y p => cases p with
        | intro w p =>
          rw [p.left,compactList,List.length_cons,Nat.mul_succ,Nat.add_comm _ ((2*k+2)*3),← Nat.add_assoc]
          apply Nat.le_trans (z _)
          apply Nat.add_le_add_right
          rw [Nat.mul_succ _ 2,Nat.mul_succ _ 1,Nat.mul_one,← Nat.add_assoc t.length,← Nat.add_assoc t.length]
          exact Nat.le_trans (u w _) (Nat.add_le_add_right
            (Nat.le_trans (u y _) (Nat.add_le_add_right (u x _) _)) _)
#print axioms highLength
#print axioms fieldSize
#print axioms compactLimit
end SatReview.Gen.Hist.VM.Query
