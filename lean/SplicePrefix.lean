import SpliceArrange
namespace SatReview.Gen.Hist.VM.Splice
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
theorem takeFits {d : Nat} (xs : Bus) (n : Nat) (h : (buf xs).length ≤ d) :
    bounded (xs.take n) d := by
  induction n generalizing xs with
  | zero => intro x hx; cases hx
  | succ n ih =>
    cases xs with
    | nil => intro x hx; cases hx
    | cons x xs =>
      intro y hy
      cases hy with
      | head => exact (splitBound h).left
      | tail _ t => exact ih xs (splitBound h).right y t

theorem dropFits {d : Nat} (xs : Bus) (n : Nat) (h : (buf xs).length ≤ d) :
    (buf (xs.drop n)).length ≤ d := by
  induction n generalizing xs with
  | zero => exact h
  | succ n ih =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons x xs => exact ih xs (splitBound h).right

def highCode := each 4 Take ;; each 6 Place ;; wipe 0
theorem highOk {d : Nat} (xs : Bus) (n : Nat) (b t : Bits) (r : Bank)
    (h : (buf xs).length ≤ d) (l : n ≤ xs.length) (z : n ≤ d) :
    Good d highCode (buf xs::b::[]::[]::Roster.ticks n::[]::[false]::t::[]::r)
      ([]::b::[]::buf (xs.take n)::[]::[]::[]::t::[]::r) := by
  let a := buf (xs.drop n)
  let y := (xs.take n).reverse
  have p := splitWalk xs [] n 0 b t r h l
  rw [Nat.zero_add] at p
  have u := Forge.Walk.exit [a,b,buf y,[]] [] ([]::Roster.ticks n::t::[]::r) p z
  have e : y.length = n := (revLength _ []).trans (takeSize xs n l)
  have k := placeWalk y [] a b t r (d:=d)
    (fun x hx => takeFits xs n h x ((reverseLists _ _).mp hx))
  have eqn : List.reverseAux y [] = xs.take n := Job.sameBus _
  rw [e,eqn] at k
  have m := Forge.Walk.exit [a,b,[],buf (xs.take n),[],[]] [] (t::[]::r) k z
  exact u.next (m.next (clearAt [] a (b::[]::buf (xs.take n)::[]::[]::[]::t::[]::r)
    (dropFits xs n h)))
#print axioms takeFits
#print axioms dropFits
#print axioms highOk
end SatReview.Gen.Hist.VM.Splice
