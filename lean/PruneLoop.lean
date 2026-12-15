import PruneItem
namespace SatReview.Gen.Hist.VM.Prune
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
open SatReview.Gen.Hist.VM.Ballot
def edge (xs : Bus) (n : Nat) := n+xs.length
def iterate := each 0 Prune.item
theorem advance (x : Wire) (xs : Bus) (n : Nat) :
    Prune.edge (x::xs) n = Prune.edge xs (n+1) := by
  rw [Prune.edge,Prune.edge,List.length_cons,show xs.length.succ = 1+xs.length from Nat.add_comm xs.length 1,Nat.add_assoc]
theorem walk (d : Nat) (a : Env) (c : Nat) (xs : Bus) (u : Bits) (n s : Nat) (r : Bank) :
    Forge.Walk d 0 Prune.item xs.length (cells (pattern a c xs) u n s r)
      (cells [false] (u.drop xs.length) (Prune.edge xs n) (total a c xs u s) r) := by
  induction xs generalizing u n s with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons x xs ih =>
    let v := guess a c x
    have z := once [] (x.plain::v::pattern a c xs) (u::Roster.ticks n::markers s []::r)
      (Prune.consume d x.plain v (pattern a c xs) u n s r)
    have m := z.append (ih (u.drop 1) (n+1) (s+loss x.plain v (firstBit u)))
    rw [Nat.add_comm 1,shift] at m
    rw [List.length_cons,Prune.advance,Ballot.total,Ballot.slot]
    exact m
def process : Piece := ⟨iterate.code,Forge.price iterate⟩
theorem runLoop (a : Env) (c : Nat) (xs : Bus) (u : Bits) (n s : Nat) (r : Bank) :
    Executes process (cells (pattern a c xs) u n s r)
      (cells [] (u.drop xs.length) (Prune.edge xs n) (total a c xs u s) r) := by
  apply Flow.charge (p:=iterate)
  exact Forge.Walk.exit [] [] _ (walk _ a c xs u n s r)
    (Nat.le_trans (Ballot.length a c xs) (Flow.field (x:=cells (pattern a c xs) u n s r) (.head _)))

#print axioms advance
#print axioms walk
#print axioms runLoop
end SatReview.Gen.Hist.VM.Prune
