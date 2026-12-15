import BallotSpec
namespace SatReview.Gen.Hist.VM.Ballot
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def cells (t u : Bits) (n s : Nat) (r : Bank) :=
  t::u::Roster.ticks n::markers s []::r
def twice (i : Nat) := put i true ;; put i true
def score (p v b : Bool) : Forge.Block :=
  if p then twice 2 ;; put 3 true else put 2 true ;; (if xor2 b v then twice 3 else pass)
def read (p v : Bool) := Forge.fork 1 (score p v)
def item := Forge.fork 0 (fun p => Forge.fork 0 (Ballot.read p))
theorem addOne (d : Nat) (p v b : Bool) (t u : Bits) (n s : Nat) (r : Bank) :
    Good d (score p v b) (cells t u n s r)
      (cells t u (n+1+bit p) (s+loss p v b) r) := by
  have a := write d [t,u] (Roster.ticks n) (markers s []::r) true
  cases p with
  | true =>
    exact (a.next (write d [t,u] (Roster.ticks (n+1)) (markers s []::r) true)).next
      (write d [t,u,Roster.ticks (n+2)] (markers s []) r true)
  | false =>
    have w := a.next (idle d (cells t u (n+1) s r))
    have z := a.next ((write d [t,u,Roster.ticks (n+1)] (markers s []) r true).next
      (write d [t,u,Roster.ticks (n+1)] (markers (s+1) []) r true))
    cases b <;> cases v
    · exact w
    · exact z
    · exact z
    · exact w
theorem consume (d : Nat) (p v : Bool) (t u : Bits) (n s : Nat) (r : Bank) :
    Good d Ballot.item (cells (p::v::t) u n s r)
      (cells t (u.drop 1) (n+1+bit p) (s+loss p v (firstBit u)) r) := by
  apply chooseBit [] (v::t) (u::Roster.ticks n::markers s []::r) p (fun a => Forge.fork 0 (Ballot.read a))
  apply chooseBit [] t (u::Roster.ticks n::markers s []::r) v (Ballot.read p)
  cases u with
  | nil =>
    exact Start.chooseEmpty [t] (Roster.ticks n::markers s []::r) (score p v)
      (addOne d p v false t [] n s r)
  | cons b u =>
    exact chooseBit [t] u (Roster.ticks n::markers s []::r) b (score p v)
      (addOne d p v b t u n s r)
#print axioms addOne
#print axioms consume
end SatReview.Gen.Hist.VM.Ballot
