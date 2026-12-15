import UnrollScan
namespace SatReview.Gen.Hist.VM.Unroll
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem walkOut {d : Nat} (vs : List Nat) (q a t : Bits) (k : Nat) (r : Bank)
    (l : (putList putNumber vs t).length ≤ d) :
    Forge.Walk d 3 Pop vs.length
      (q::pile vs a::[]::Roster.ticks (k+vs.length)::[]::[]::[false]::r)
      (q::a::[]::Roster.ticks k::[]::[]::Mask.table vs::r) := by
  induction vs generalizing k a with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons v vs ih =>
    let s := putList putNumber vs t
    have p : (putNumber v s).length ≤ d := Nat.le_of_succ_le l
    have h := ih (putNumber v a) (k+1) (Nat.le_trans (numberMonotone _ _) p)
    rw [Nat.succ_add] at h
    have u := PopOk q a (Roster.ticks k) (Mask.table vs) (Forge.binary v) r
      (Nat.le_trans (encodedRoom v s) p)
    have b := once [q,putNumber v a,[]] (Roster.ticks k) ([]::[]::Mask.table vs::r) u
    exact h.append b

def readCode := Head ;; each 29 Store ;; put 6 false ;; each 3 Pop
theorem backOk {d : Nat} (vs : List Nat) (q t : Bits) (r : Bank)
    (l : (putList putNumber vs t).length ≤ d) (w : vs.length ≤ d) :
    Good d (put 6 false ;; each 3 Pop)
      (q::pile vs []::[]::Roster.ticks vs.length::[]::[]::[]::r)
      (q::[]::[]::[]::[]::[]::Mask.table vs::r) := by
  have b := walkOut vs q [] t 0 r l
  rw [Nat.zero_add] at b
  exact (write d [q,pile vs [],[],Roster.ticks vs.length,[],[]] [] r false).next
    (Forge.Walk.exit [q,[],[]] [] ([]::[]::Mask.table vs::r) b w)
#print axioms walkOut
#print axioms backOk
end SatReview.Gen.Hist.VM.Unroll
