import EmitDispatch
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
def fieldCost (x : Wire) := 2*(digitsOf x).length+1
theorem packetLen (a b : Bits) : (packetWord a b).length = 2*a.length+1+b.length := by
  rw [packetWord,frameLength,revLen,List.length_nil,Nat.add_zero a.length]

theorem fieldLen (v : Args) (g : Bits) :
    (fields v g).length = fieldCost v.a + (fieldCost v.b + (fieldCost v.c +
      (fieldCost v.z + (g.length+4)))) := by
  rw [fields,packetLen,packetLen,packetLen,packetLen]
  rfl

theorem fieldContains (x : Wire) : (digitsOf x).length ≤ fieldCost x := by
  have h := Nat.mul_le_mul_right (digitsOf x).length (show 1 ≤ 2 by decide)
  rw [Nat.one_mul] at h
  exact Nat.le_trans h (Nat.le_succ _)

theorem fieldsFit {d : Nat} (v : Args) (g : Bits) (h : (fields v g).length ≤ d) :
    Fits v d ∧ g.length ≤ d := by
  rw [fieldLen] at h
  have b := Nat.le_trans (Nat.le_add_left _ _) h
  have c := Nat.le_trans (Nat.le_add_left _ _) b
  have z := Nat.le_trans (Nat.le_add_left _ _) c
  have a {x : Wire} {k : Nat} (e : fieldCost x+k ≤ d) :=
    Nat.le_trans (fieldContains x) (Nat.le_trans (Nat.le_add_right _ _) e)
  exact ⟨⟨a h,a b,a c,a z⟩,Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_left _ _) z)⟩

theorem gateRange (a : Gate) (g : Bits) :
    g.length ≤ (gateBits a g).length ∧ (gateBits a g).length ≤ g.length+9 := by
  have e (k : Nat) (h : k ≤ 9) :=
    And.intro (Nat.le_add_right g.length k) (Nat.add_le_add_left h g.length)
  cases a
  · exact e 1 (by decide)
  · exact e 2 (by decide)
  · exact e 3 (by decide)
  · exact e 4 (by decide)
  · exact e 9 (by decide)
  · exact e 6 (by decide)
#print axioms packetLen
#print axioms fieldLen
#print axioms fieldContains
#print axioms fieldsFit
#print axioms gateRange
end SatReview.Gen.Hist.VM.Emit
