import ScaleDouble
namespace SatReview.Gen.Hist.VM.Scale
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def finalState (q u n : Nat) (r : Bank) : Bank :=
  Forge.binary q::Forge.binary u::[]::[]::[]::tally n::[]::[]::Forge.binary n::r

theorem shiftWalk (d q u n j : Nat) (r : Bank) :
    Forge.Walk d 7 twiceCode j (Forge.binary q::Forge.binary u::[]::[]::[]::tally n::[]::
      Roster.ticks j::Forge.binary n::r)
      (Forge.binary (q*2^j)::Forge.binary u::[]::[]::[]::tally n::[]::
        [false]::Forge.binary n::r) := by
  induction j generalizing q with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one]
    exact Forge.Walk.nil _ _ _ _
  | succ j ih =>
    have a := once [Forge.binary q,Forge.binary u,[],[],[],tally n,[]]
      (Roster.ticks j) (Forge.binary n::r) (twiceOk d q _)
    have b := a.append (ih (2*q))
    rw [Nat.add_comm 1 j,Rank.reassoc,Nat.mul_comm 2, Rank.reassoc] at b
    exact b

theorem shiftOk {d : Nat} (q u n j : Nat) (r : Bank) (l : j ≤ d) :
    Good d (each 7 twiceCode) (Forge.binary q::Forge.binary u::[]::[]::[]::tally n::[]::
      Roster.ticks j::Forge.binary n::r) (finalState (q*2^j) u n r) :=
  Forge.Walk.exit [Forge.binary (q*2^j),Forge.binary u,[],[],[],tally n,[]] [] (Forge.binary n::r)
    (shiftWalk d q u n j r) l
#print axioms shiftWalk
#print axioms shiftOk
end SatReview.Gen.Hist.VM.Scale
