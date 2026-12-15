import BallotItem
namespace SatReview.Gen.Hist.VM.Ballot
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def edge (xs : Bus) (n : Nat) := n+xs.length+count xs
def iterate := each 0 Ballot.item
theorem shift (u : Bits) (k : Nat) : (u.drop 1).drop k = u.drop (k+1) := by
  cases u with
  | nil => cases k <;> rfl
  | cons => rfl
theorem advance (x : Wire) (xs : Bus) (n : Nat) :
    edge (x::xs) n = edge xs (n+1+bit x.plain) := by
  rw [edge,edge,List.length_cons,count,show xs.length.succ = 1+xs.length from Nat.add_comm xs.length 1,← Nat.add_assoc,
    ← Nat.add_assoc, Nat.add_right_comm (n+1) xs.length]
theorem walk (d : Nat) (a : Env) (c : Nat) (xs : Bus) (u : Bits) (n s : Nat) (r : Bank) :
    Forge.Walk d 0 Ballot.item xs.length (cells (pattern a c xs) u n s r)
      (cells [false] (u.drop xs.length) (edge xs n) (total a c xs u s) r) := by
  induction xs generalizing u n s with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons x xs ih =>
    let v := guess a c x
    have z := once [] (x.plain::v::pattern a c xs) (u::Roster.ticks n::markers s []::r)
      (consume d x.plain v (pattern a c xs) u n s r)
    have m := z.append (ih (u.drop 1) (n+1+bit x.plain) (s+loss x.plain v (firstBit u)))
    rw [Nat.add_comm 1,shift] at m
    rw [List.length_cons,advance,total,slot]
    exact m
theorem length (a : Env) (c : Nat) (xs : Bus) : xs.length ≤ (pattern a c xs).length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih => exact Nat.succ_le_succ (Nat.le_trans ih (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)))
def process : Piece := ⟨iterate.code,Forge.price iterate⟩
theorem runLoop (a : Env) (c : Nat) (xs : Bus) (u : Bits) (n s : Nat) (r : Bank) :
    Executes process (cells (pattern a c xs) u n s r)
      (cells [] (u.drop xs.length) (edge xs n) (total a c xs u s) r) := by
  apply Flow.charge (p:=iterate)
  exact Forge.Walk.exit [] [] _ (walk _ a c xs u n s r)
    (Nat.le_trans (Ballot.length a c xs) (Flow.field (x:=cells (pattern a c xs) u n s r) (.head _)))
#print axioms shift
#print axioms advance
#print axioms walk
#print axioms length
#print axioms runLoop
end SatReview.Gen.Hist.VM.Ballot
