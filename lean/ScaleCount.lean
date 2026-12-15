import ScaleCopy
namespace SatReview.Gen.Hist.VM.Scale
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def stepC := Read ;; increment 8
def stateC (q j v : Bits) (n : Nat) (ys : List Nat) (r : Bank) :=
  q::[]::[]::[]::tally n::[]::Mask.table ys::j::Forge.binary n::v::r

theorem countBound (ys : List Nat) : ys.length ≤ (Mask.table ys).length := by
  induction ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih => exact Nat.succ_le_succ (Nat.le_trans ih (numberMonotone x _))

theorem counted {d : Nat} (q j v : Bits) (n : Nat) (ys : List Nat) (r : Bank)
    (l : (Mask.table ys).length ≤ d) (h : ys.length+n ≤ d) :
    Forge.Walk d 6 stepC ys.length (stateC q j v n ys r)
      (stateC q j v (ys.length+n) [] r) := by
  induction ys generalizing n with
  | nil =>
    rw [List.length_nil,Nat.zero_add]
    exact Forge.Walk.nil _ _ _ _
  | cons x xs ih =>
    have a : (putNumber x (Mask.table xs)).length ≤ d := Nat.le_of_succ_le l
    have b := Nat.le_trans (numberMonotone _ _) a
    have c := ReadOk q (tally n) j (Forge.binary n) v (Forge.binary x) (Mask.table xs) r
      (Nat.le_trans (encodedRoom _ _) a)
    have u := incrementOk (i:=n) (Nat.le_trans (Nat.le_add_left _ _) h)
      [q,[],[],[],tally (n+1),[],Mask.table xs,j] (v::r)
    have k := once [q,[],[],[],tally n,[]] (putNumber x (Mask.table xs))
      (j::Forge.binary n::v::r) (c.next u)
    rw [List.length_cons,Nat.succ_add] at h
    have m := k.append (ih (n+1) b h)
    rw [Nat.add_comm 1] at m
    rw [List.length_cons,Nat.succ_add]
    exact m
#print axioms countBound
#print axioms counted
end SatReview.Gen.Hist.VM.Scale
