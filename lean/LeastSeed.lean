import LeastIterate
namespace SatReview.Gen.Hist.VM.Least
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def seed := put 15 false ;; put 16 true
def first (a : Bits) (n : Nat) (r : Bank) :=
  []::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[false]::[]::[]::tally n::ones n::a::r
def seeds (k n : Nat) (r : Bank) :=
  []::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::Roster.ticks (2^k)::Roster.ticks n::Roster.ticks k::r
def head (k n j : Nat) :=
  first (Roster.ticks (2^k)) j [Roster.ticks n]
theorem seedWalk (d k n : Nat) (r : Bank) (m j : Nat) :
    Forge.Walk d 19 seed m (Least.head k n j ++ (Roster.ticks m::r))
      (Least.head k n (j+m) ++ ([false]::r)) := by
  induction m generalizing j with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ m ih =>
    let t := Roster.ticks (2^k)::Roster.ticks n::Roster.ticks m::r
    let u : Bank := [[],[],[],[],[],[],[],[],[],[],[],[],[false],[],[]]
    have a := write d u (tally j) (ones j::t) false
    have b := write d (u++[tally (j+1)]) (ones j) t true
    have z := (once (Least.head k n j) (Roster.ticks m) r (a.next b)).append (ih (j+1))
    rw [Nat.add_comm 1 m,Nat.add_right_comm j 1 m] at z
    exact z
def setup := put 12 false ;; each 19 seed
theorem init {d k : Nat} (n : Nat) (r : Bank) (l : k ≤ d) :
    Good d Least.setup (seeds k n r) (prefixB k 0 ++ (Roster.ticks n::[]::r)) := by
  have h := seedWalk d k n r k 0
  rw [Nat.zero_add] at h
  exact (write d [[],[],[],[],[],[],[],[],[],[],[],[]] [] ([]::[]::[]::[]::Roster.ticks (2^k)::Roster.ticks n::Roster.ticks k::r) false).next
    (Forge.Walk.exit (Least.head k n k) [] r h l)
#print axioms seedWalk
#print axioms init
end SatReview.Gen.Hist.VM.Least
