import CharacterEmit
namespace SatReview.Gen.Hist.VM.Character
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def pointer (k : Nat) : Nat → Bits
  | 0 => dec (Direct.word k 0)
  | n+1 => Direct.word k n
theorem move (k n : Nat) (h : n < 2^k) :
    dec (Direct.word k n) = pointer k n := by
  cases n with
  | zero => rfl
  | succ n => exact Character.lower k _ (Nat.succ_pos n) h
theorem startPoint (k : Nat) : pointer k (2^k) = ones k := by
  have h (n : Nat) (p : 0 < n) : pointer k n = counter k n := by
    cases n with
    | zero => cases p
    | succ => rfl
  exact (h _ (powPos _)).trans (first k)
def rowsAt (k : Nat) (as : List Nat) (ts : List Nat) := ts.map (fun j => Character.row k j as)
def tail (k : Nat) (as : List Nat) (j : Nat) (ts : List Nat) :=
  Matrix.stream k (List.enumFrom j (rowsAt k as ts))
def front (k : Nat) (as : List Nat) (n : Nat) (ts : List Nat) :=
  [[],[],[],[],pointer k n,[],Character.codes k as,Character.tail k as n ts]
theorem loop {d k : Nat} (as : List Nat) (n : Nat) (ts : List Nat) (r : Bank)
    (l : k ≤ d) (q : (Character.codes k as).length ≤ d) (h : n ≤ 2^k) :
    Forge.Walk d 8 Character.emit n
      (front k as n ts ++ (Roster.ticks n::r))
      (front k as 0 (List.range.loop n ts) ++ ([false]::r)) := by
  induction n generalizing ts with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ n ih =>
    have u := emitOk n as (Character.tail k as (n+1) ts) (Roster.ticks n::r) l q
    rw [move k n h] at u
    have e := once (front k as (n+1) ts) (Roster.ticks n) r u
    have t := e.append (ih (n::ts) (Nat.le_of_succ_le h))
    rw [Nat.add_comm 1] at t
    exact t
#print axioms move
#print axioms startPoint
#print axioms loop
end SatReview.Gen.Hist.VM.Character
