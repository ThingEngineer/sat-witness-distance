import CircuitStep
namespace SatReview.Gen.Hist.VM.Circuit
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem fieldRoom (a : Args) (m : Mode) (g : Bits) (x : Wire)
    (e : x = a.c ∨ x = a.z) :
    fieldCost x+2+g.length ≤ (true::fields a (tag m g)).length := by
  have l : g.length ≤ (tag m g).length := by
    cases m
    · exact Nat.le_succ _
    · exact Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)
    · exact Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)
  rw [List.length_cons,fieldLen,Nat.add_assoc,Nat.add_comm 2]
  have b := Nat.add_le_add l (show 2 ≤ 4 by decide)
  apply Nat.le_trans _ (Nat.le_succ _)
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  cases e with
  | inl h =>
    rw [h]
    exact Nat.add_le_add_left (Nat.le_trans b (Nat.le_add_left _ _)) _
  | inr h =>
    rw [h]
    exact Nat.le_trans (Nat.add_le_add_left b _) (Nat.le_add_left _ _)
theorem size (es : Entries) (k : Bits) (v : Bool) :
    (Ledger.tape (Circuit.write k v es)).length = (Ledger.tape es).length+(2*k.length+1+2) := by
  rw [Circuit.write,Ledger.tape,token,List.length_cons,packetLen,List.length_cons]
  rw [Nat.add_comm (Ledger.tape es).length,Nat.add_right_comm (2*k.length+1) 2]
  rfl
theorem roomAdd (es : Entries) (x : Wire) (v : Bool) (g s : Bits)
    (h : fieldCost x+2+g.length ≤ s.length) :
    (Ledger.tape (Circuit.write (digitsOf x) v es)).length + g.length ≤
      (Ledger.tape es).length + s.length := by
  rw [Circuit.size,Nat.add_assoc]
  exact Nat.add_le_add_left h _
#print axioms fieldRoom
#print axioms size
#print axioms roomAdd
end SatReview.Gen.Hist.VM.Circuit
