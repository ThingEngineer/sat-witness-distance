import ScaleDevice
namespace SatReview.Gen.Hist.VM.Splice
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def trimStep := eat 4 ;; put 7 true
def trimState (a b : Bits) (w j k : Nat) (r : Bank) :=
  a::b::[]::[]::Roster.ticks w::Roster.ticks j::[false]::Roster.ticks k::[]::r

theorem trimWalk (d : Nat) (a b : Bits) (w j k : Nat) (r : Bank) :
    Forge.Walk d 5 trimStep j (trimState a b (w+j) j k r)
      (trimState a b w 0 (k+j) r) := by
  induction j generalizing k with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ j ih =>
    let t := Roster.ticks (w+j)
    let u := Roster.ticks j
    let v := Roster.ticks k
    have p := dropBit d [a,b,[],[]] t (u::[false]::v::[]::r) true
    have z := write d [a,b,[],[],t,u,[false]] v ([]::r) true
    have h := once [a,b,[],[],true::t] u ([false]::v::[]::r) (p.next z)
    have x := h.append (ih (k+1))
    rw [Nat.add_comm 1 j,Nat.succ_add] at x
    exact x

theorem trimOk {d : Nat} (a b : Bits) (w j : Nat) (r : Bank)
    (l : j ≤ w) (u : w ≤ d) :
    Good d (each 5 trimStep) (trimState a b w j 0 r)
      (a::b::[]::[]::Roster.ticks (w-j)::[]::[false]::Roster.ticks j::[]::r) := by
  have h := trimWalk d a b (w-j) j 0 r
  rw [cancelSub l,Nat.zero_add] at h
  exact Forge.Walk.exit [a,b,[],[],Roster.ticks (w-j)] [] ([false]::Roster.ticks j::[]::r)
    h (Nat.le_trans l u)
#print axioms trimWalk
#print axioms trimOk
end SatReview.Gen.Hist.VM.Splice
