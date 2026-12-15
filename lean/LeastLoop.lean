import LeastSave
namespace SatReview.Gen.Hist.VM.Least
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def master (k : Nat) (xs : List Nat) := Character.codes k (0::xs)
def front (k n : Nat) (xs : List Nat) :=
  [[],[],[],[],[],[],[],Character.pointer k n,[],[],[],[],master k xs]
def state (k n : Nat) (xs : List Nat) (u : Bits) (r : Bank) :=
  front k n xs ++ (Roster.ticks n::u::r)
theorem walk {d k : Nat} (n : Nat) (xs : List Nat) (u : Bits) (r : Bank)
    (l : k ≤ d) (q : (master k xs).length ≤ d) (p : n ≤ 2^k) (h : u.length ≤ d) :
    Forge.Walk d 13 Least.unit n (state k n xs u r)
      (state k 0 xs (best k xs n u) r) := by
  induction n generalizing u with
  | zero =>
    have e : best k xs 0 u = u := if_neg (Nat.not_lt_zero _)
    rw [e]
    exact Forge.Walk.nil _ _ _ _
  | succ n ih =>
    let x := Direct.word k n
    let m := master k xs
    let s := Roster.ticks n
    let v := Triplet.accepts k n (0::xs)
    let w := Least.select v x u
    have b : x.length ≤ d := Nat.le_trans (Nat.le_of_eq (serializeLength k (asBit n))) l
    have y := Triplet.codeOk (0::xs) (s::u::r) l (show n < 2^k from p) q
    have c := saveOk v x m s u r b h
    have e := lowerOk x m s w r b
    rw [Character.move k n p] at e
    have j := write d [[]] [] ([]::[]::[]::[]::[]::x::[]::[]::[]::[]::m::s::u::r) true
    have z := once (front k (n+1) xs) s (u::r) (j.next (y.next (c.next e)))
    have hu : w.length ≤ d := by
      have t (j : Bool) : (Least.select j x u).length ≤ d := by
        cases j <;> first | exact b | exact h
      exact t v
    have t := z.append (ih w (Nat.le_of_succ_le p) hu)
    rw [Nat.add_comm 1] at t
    rw [Least.step]
    exact t
#print axioms walk
end SatReview.Gen.Hist.VM.Least
