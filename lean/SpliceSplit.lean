import SpliceLow
namespace SatReview.Gen.Hist.VM.Splice
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def buf (xs : Bus) := Trial.pack xs []
theorem splitBound {d : Nat} {x : Wire} {xs : Bus} (h : (buf (x::xs)).length ≤ d) :
    (digitsOf x).length ≤ d ∧ (buf xs).length ≤ d := by
  refine ⟨Nat.le_trans (Divider.keyFits _ x (.head _)) h,?_⟩
  rw [buf,Trial.pack,packetLen] at h
  exact Nat.le_trans (Nat.le_add_left _ _) h

theorem splitWalk {d : Nat} (xs us : Bus) (n k : Nat) (b t : Bits) (r : Bank)
    (h : (buf xs).length ≤ d) (l : n ≤ xs.length) :
    Forge.Walk d 4 Take n
      (buf xs::b::buf us::[]::Roster.ticks n::[]::Roster.ticks k::t::[]::r)
      (buf (xs.drop n)::b::buf (List.reverseAux (xs.take n) us)::[]::[false]::[]::
        Roster.ticks (k+n)::t::[]::r) := by
  induction n generalizing xs us k with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ n ih =>
    cases xs with
    | nil => exact False.elim (Nat.not_lt_zero n l)
    | cons x xs =>
      have p := TakeOk b (buf us) (Roster.ticks n) (Roster.ticks k) t (digitsOf x) (buf xs)
        r (splitBound h).left
      have u := once [buf (x::xs),b,buf us,[]] (Roster.ticks n) ([]::Roster.ticks k::t::[]::r) p
      have a := u.append (ih xs (x::us) (k+1) (splitBound h).right (Nat.le_of_succ_le_succ l))
      rw [Nat.add_comm 1 n,Nat.succ_add] at a
      exact a
#print axioms splitBound
#print axioms splitWalk
end SatReview.Gen.Hist.VM.Splice
