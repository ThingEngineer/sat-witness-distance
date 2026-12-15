import AffineBuild
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
-- The query can grow by at most one bit per virtual step. Cancel the
-- preserved registers, including the arbitrary unused random suffix.
theorem bufferSize (x a : Bits) (j : Nat) (h : a.length ≤ lengthFor x j) :
    (buffer x a (j+1)).length ≤ a.length + runningTime x j := by
  have l := produceRun x a [] j [] h
  let y := buffer x a (j+1)
  have z : mass (cells x [] [] (j+1) y (leading x) 0 0 []) ≤
      mass (cells x a [] j [] 0 0 0 []) + runningTime x j := routeMass l
  have p : mass (cells x a [] j [] 0 0 0 []) = x.length+(j+a.length) := by
    unfold cells
    repeat rw [mass]
    rw [tallyLen,List.length_nil,Nat.zero_add]
    rw [Nat.add_comm a.length]
    rfl
  have v : x.length+(j+y.length) ≤ mass (cells x [] [] (j+1) y (leading x) 0 0 []) := by
    unfold cells
    rw [mass,mass,mass,mass,mass,List.length_nil,Nat.zero_add,Nat.zero_add,tallyLen]
    exact Nat.add_le_add_left (Nat.add_le_add (Nat.le_succ _) (Nat.le_add_right _ _)) _
  have t := Nat.le_trans v z
  rw [p,Nat.add_assoc x.length,Nat.add_assoc j] at t
  exact plusCancel (plusCancel t)

theorem packetLength (x a : Bits) (j : Nat) (h : a.length ≤ lengthFor x j) :
    (assembled x a (j+1)).length ≤ a.length + runningTime x j := by
  rw [← bufferReverse,revLen,List.length_nil,Nat.add_zero]
  exact bufferSize x a j h
#print axioms bufferSize
#print axioms packetLength
end SatReview.Gen.Hist.VM.Aff
