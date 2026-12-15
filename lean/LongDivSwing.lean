import LongDivSteps
namespace SatReview.Gen.Hist.VM.LongDiv
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def swing := each 6 tick
theorem swingOk {d i j k : Nat} (g q : Bits) (r : Bank) (l : i+j+1 ≤ d) (p : k ≤ i+j+1) :
    ∃ v n s, n+s = i+j ∧ i+k = n+(i+j+1)*bit v ∧
      Good d swing (state g q false i j k r) (cell g q v n s ([]::r)) := by
  have f := Nat.le_trans p l
  cases Nat.lt_or_ge j k with
  | inr h =>
    cases Nat.le.dest h with
    | intro s e =>
      have a := advance d g q r false i s k 0
      rw [Nat.zero_add,Nat.add_comm s k,e] at a
      exact ⟨false,i+k,s,by rw [Nat.add_assoc,e],rfl,
        Forge.Walk.exit (prefixAt g q false (i+k) s) [] r a f⟩
  | inl h =>
    cases Nat.le.dest h with
    | intro n e =>
      rw [Nat.succ_add,Nat.add_comm j n] at e
      have u : n ≤ i+j := Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq e) p))
      cases Nat.le.dest u with
      | intro s z =>
        have b : i+j = s+n := z.symm.trans (Nat.add_comm n s)
        have a := overflow d g q r i j n s b (Nat.le_of_succ_le l)
        rw [Nat.add_succ] at a
        rw [e] at a
        have y : i+k = n+(i+j+1)*bit true := by
          rw [← e,show bit true = 1 from rfl,Nat.mul_one,Nat.add_succ,← Nat.add_assoc i,
            Nat.add_comm i n,Nat.add_assoc]
          rfl
        exact ⟨true,n,s,z,y,Forge.Walk.exit (prefixAt g q true n s) [] r a f⟩
#print axioms swingOk
end SatReview.Gen.Hist.VM.LongDiv
