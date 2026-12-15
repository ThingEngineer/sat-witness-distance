import ReplayTake
namespace SatReview.Gen.Hist.VM.Replay
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem busWalk {d : Nat} (xs ys : Bus) (g i z o : Bits) (k : Nat) (r : Bank)
    (h : (ownerBits xs).length ≤ d) :
    Forge.Walk d 14 Take xs.length
      (cellsLike g i z o (Roster.ticks k) (Trial.pack ys []) [] ++ (ownerBits xs::r))
      (cellsLike g i z o (Roster.ticks (k+xs.length)) (Trial.pack (List.reverseAux xs ys) []) [] ++
        ([false]::r)) := by
  induction xs generalizing ys k with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons x xs ih =>
    have l : (packetWord (digitsOf x) (ownerBits xs)).length ≤ d := Nat.le_of_succ_le h
    rw [packetLen] at l
    have u := Nat.le_trans (Nat.le_add_left _ _) l
    have t := Nat.mul_le_mul_right (digitsOf x).length (by decide : 1 ≤ 2)
    rw [Nat.one_mul] at t
    have s := Nat.le_trans t (Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_add_right _ _) l))
    have v := TakeOk g i z o (Roster.ticks k) (Trial.pack ys []) (digitsOf x) (ownerBits xs) r s
    have a := once (cellsLike g i z o (Roster.ticks k) (Trial.pack ys []) [])
      (packetWord (digitsOf x) (ownerBits xs)) r v
    have b := a.append (ih (x::ys) (k+1) u)
    rw [Nat.add_comm 1,Nat.succ_add] at b
    exact b

theorem busLength (xs : Bus) : xs.length ≤ (ownerBits xs).length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have t : (ownerBits xs).length ≤ (packetWord (digitsOf x) (ownerBits xs)).length := by
      rw [packetLen]; exact Nat.le_add_left _ _
    exact Nat.succ_le_succ (Nat.le_trans ih t)
#print axioms busWalk
#print axioms busLength
end SatReview.Gen.Hist.VM.Replay
