import LongDivWrap
namespace SatReview.Gen.Hist.VM.LongDiv
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def state (g q : Bits) (v : Bool) (i j k : Nat) (r : Bank) :=
  cell g q v i j (Roster.ticks k::r)
def prefixAt (g q : Bits) (v : Bool) (i j : Nat) :=
  [g,q,[Revise.live q],[v],Roster.ticks i,Roster.ticks j]
variable (d : Nat) (g q : Bits) (r : Bank)
theorem advance (v : Bool) (i j k n : Nat) :
    Forge.Walk d 6 tick k (state g q v i (j+k) (n+k) r)
      (state g q v (i+k) j n r) := by
  induction k generalizing i with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ k ih =>
    have p := LongDiv.up d g q (Roster.ticks (n+k)::r) v i (j+k)
    have a := once (prefixAt g q v i (j+k+1)) (Roster.ticks (n+k)) r p
    have t := a.append (ih (i+1))
    rw [Nat.add_comm 1,Nat.succ_add] at t
    exact t
theorem overflow (i j n s : Nat) (h : i+j = s+n) (l : i+j ≤ d) :
    Forge.Walk d 6 tick (n+j+1) (state g q false i j (n+j+1) r)
      (state g q true n s 0 r) := by
  have a := advance d g q r false i 0 j (n+1)
  rw [Nat.zero_add,Nat.succ_add] at a
  have b := once (prefixAt g q false (i+j) 0) (Roster.ticks n) r
    (wrap d g q (Roster.ticks n::r) l)
  have c := advance d g q r true 0 s n 0
  rw [Nat.zero_add,← h] at c
  have u := (a.append b).append c
  rw [Nat.add_comm (j+1) n] at u
  exact u
#print axioms advance
#print axioms overflow
end SatReview.Gen.Hist.VM.LongDiv
