import PollLoad
namespace SatReview.Gen.Hist.VM.Poll
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def pushN (i : Nat) : Nat → Forge.Block
  | 0 => pass
  | n+1 => pushN i n ;; put i true
theorem pushes (d : Nat) (x : Bank) (t : Bits) (r : Bank) (n k : Nat) :
    Good d (pushN x.length n) (x++(markers k t::r)) (x++(markers (k+n) t::r)) := by
  induction n with
  | zero => exact idle _ _
  | succ n ih => exact ih.next (write d x (markers (k+n) t) r true)
def award (a b : Nat) := Forge.fork 0 (fun f => pushN 8 a ;; pushN 9 (b*bit f))
def head (p m w : Bits) : Bank := [[],[],[],[],p,m,w]
def bottom (k n s : Nat) (r : Bank) := Roster.ticks k::Roster.ticks n::markers s []::r
def desk (p m w : Bits) (k n s : Nat) (r : Bank) :=
  Poll.head p m w ++ bottom k n s r
def loaded (p m w : Bits) (k n s : Nat) (f : Bool) (r : Bank) :=
  Ballot.result f (p::m::w::bottom k n s r)
theorem awardOk (d a b : Nat) (p m w : Bits) (k n s : Nat) (f : Bool) (r : Bank) :
    Good d (award a b) (Poll.loaded p m w k n s f r) (desk p m w k (n+a) (s+b*bit f) r) := by
  apply chooseBit [] [] ([]::[]::[]::p::m::w::bottom k n s r) f
    (fun y => pushN 8 a ;; pushN 9 (b*bit y))
  exact (pushes d [[],[],[],[],p,m,w,Roster.ticks k] [false] (markers s []::r) a n).next
    (pushes d [[],[],[],[],p,m,w,Roster.ticks k,Roster.ticks (n+a)] [] r (b*bit f) s)
#print axioms pushes
#print axioms awardOk
end SatReview.Gen.Hist.VM.Poll
