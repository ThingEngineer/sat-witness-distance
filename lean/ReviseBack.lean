import ReviseSplit
namespace SatReview.Gen.Hist.VM.Revise
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def insert (b h : Bool) := if b || h then put 1 b ;; put 2 true else put 2 false
def back := Forge.fork 4 (fun b => Forge.fork 2 (insert b))
def saved (q z t : Bits) (k : Nat) (r : Bank) :=
  q::z::[live z]::[]::t::Roster.ticks k::r
theorem insertOk (d : Nat) (q z t : Bits) (r : Bank) (b : Bool) :
    Good d (insert b (live z)) (q::z::[]::[]::t::r)
      (q::prepend b z::[live (prepend b z)]::[]::t::r) := by
  have a := (Forge.write d [q] z ([]::[]::t::r) b).next
    (Forge.write d [q,b::z] [] ([]::t::r) true)
  cases b with
  | true => exact a
  | false =>
    cases z with
    | nil => exact Forge.write d [q,[]] [] ([]::t::r) false
    | cons _ _ => exact a
theorem one (d : Nat) (q z t : Bits) (k : Nat) (r : Bank) (b : Bool) :
    Forge.Walk d 5 back 1 (saved q z (b::t) (k+1) r)
      (saved q (prepend b z) t k r) := by
  let u := Roster.ticks k
  have a := chooseBit [q,z] [] ([]::t::u::r) (live z) (insert b) (insertOk d q z t (u::r) b)
  have c := chooseBit [q,z,[live z],[]] t (u::r) b (fun v => Forge.fork 2 (insert v)) a
  exact once [q,z,[live z],[],b::t] u r c
theorem backward (d : Nat) (a q t : Bits) (k : Nat) (r : Bank) :
    Forge.Walk d 5 back a.length (saved q [] (rev a t) (a.length+k) r)
      (saved q (norm a) t k r) := by
  induction a generalizing t k with
  | nil => rw [List.length_nil,Nat.zero_add]; exact Forge.Walk.nil _ _ _ _
  | cons x a ih =>
    rw [List.length_cons,Nat.succ_add]
    exact (ih (x::t) (k+1)).append (one d q (norm a) t k r x)
#print axioms insertOk
#print axioms one
#print axioms backward
end SatReview.Gen.Hist.VM.Revise
