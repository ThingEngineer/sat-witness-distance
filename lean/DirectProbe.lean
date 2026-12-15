import DirectInit
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
def copyTime (s t : Nat) := 3*s+1+(2*s+1)+(2*t+1)+(3*t+1)

theorem copyRun (x y b j w : Bits) (r : Bank) :
    Route code ⟨16,bank x y b j w r⟩ (copyTime y.length w.length)
      ⟨81,w::y::[]::[]::[]::saved (rev x []) (rev y []) (rev b []) (rev j []) w r⟩ := by
  let a := rev x []
  let c := rev b []
  let d := rev j []
  have h := move16 [] [] [] [] [] a (rev y []) (c::d::w::[]::r)
  rw [undo,revLen,List.length_nil] at h
  have u := move27 [] y (rev w []) [] [] a (rev y []) c d [] ([]::r)
  rw [undo,revLen,List.length_nil] at u
  exact ((h.join (move21 [] y y [] [] a [] (c::d::w::[]::r))).join
    (move24 [] y [] [] [] a (rev y []) c d w ([]::r))).join u

def probeTime (s : Nat) := copyTime s s + checkTime s

theorem probe (x y b j w : Bits) (r : Bank) (l : w.length ≤ y.length) :
    Route code ⟨16,bank x y b j w r⟩ (probeTime y.length)
      ⟨leave (test y w),bank x y b j w r⟩ := by
  have a : copyTime y.length w.length ≤ copyTime y.length y.length :=
    Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2 l) _) _)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3 l) _)
  exact ((copyRun x y b j w r).weaken a).join (checkRun x y b j w r l)
#print axioms copyRun
#print axioms probe
end SatReview.Gen.Hist.VM.Direct
