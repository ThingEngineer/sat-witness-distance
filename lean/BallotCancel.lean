import BallotLoop
namespace SatReview.Gen.Hist.VM.Ballot
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def cmp := each 2 (eat 3)
def state (n s : Nat) (r : Bank) := cells [] [] n s r
theorem dec (d n s : Nat) (r : Bank) :
    Good d (eat 3) (state n s r) (state n (s-1) r) := by
  cases s with
  | zero =>
    have v := VM.Step.take (arena [[],[],Roster.ticks n]) [] r
      (show At (discard 7) 0 (.take 7 1 1 1) from rfl)
    exact ⟨Route.one v⟩
  | succ s => exact dropBit d [[],[],Roster.ticks n] (markers s []) r true
theorem sub (s n : Nat) : s-1-n = s-(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.pred ih
theorem remove (d n s : Nat) (r : Bank) :
    Forge.Walk d 2 (eat 3) n (state n s r) (state 0 (s-n) r) := by
  induction n generalizing s with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ n ih =>
    have a := once [[],[]] (Roster.ticks n) (markers s []::r) (dec d n s r)
    have u := a.append (ih (s-1))
    rw [Nat.add_comm 1, Ballot.sub] at u
    exact u
def rest (k : Nat) (r : Bank) : Bank := []::[]::[]::markers k []::r
theorem cancel {d n : Nat} (s : Nat) (r : Bank) (l : n ≤ d) :
    Good d Ballot.cmp (state n s r) (Ballot.rest (s-n) r) :=
  Forge.Walk.exit [[],[]] [] (markers (s-n) []::r) (remove d n s r) l
#print axioms dec
#print axioms sub
#print axioms remove
#print axioms cancel
end SatReview.Gen.Hist.VM.Ballot
