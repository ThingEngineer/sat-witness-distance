import QueryTriple
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
theorem sumBound (i j k s : Nat) :
    1+rowTime i j k+1+3*s ≤ 3*((i+1+((j+1+((k+1+((s+1)+1)+1)+1)+1)+1)+1)+1) := by
  simp only [rowTime,sendTime,Nat.mul_add,Nat.mul_one,Nat.mul_succ,Nat.add_assoc,
    Nat.succ_add,Nat.add_succ,Nat.zero_add,Nat.add_zero]
  have u (x : Nat) := Nat.mul_le_mul_right x (show 2 ≤ 3 by decide)
  have v := Nat.add_le_add (u i) (Nat.add_le_add (u j) (Nat.add_le_add_right (u k) (3*s)))
  exact Nat.add_le_add v (show 19 ≤ 33 by decide)
#print axioms sumBound
end SatReview.Gen.Hist.VM.Query
