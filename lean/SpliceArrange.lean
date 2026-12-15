import SpliceSplit
namespace SatReview.Gen.Hist.VM.Splice
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def bounded (xs : Bus) (d : Nat) := ∀ x, x ∈ xs → (digitsOf x).length ≤ d

theorem placeWalk {d : Nat} (xs us : Bus) (a b t : Bits) (r : Bank) (h : bounded xs d) :
    Forge.Walk d 6 Place xs.length
      (a::b::buf xs::buf us::[]::[]::Roster.ticks xs.length::t::[]::r)
      (a::b::[]::buf (List.reverseAux xs us)::[]::[]::[false]::t::[]::r) := by
  induction xs generalizing us with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons x xs ih =>
    let k := Roster.ticks xs.length
    have p := PlaceOk a b (buf us) k t (digitsOf x) (buf xs) r (h x (.head _))
    have u := once [a,b,buf (x::xs),buf us,[],[]] k (t::[]::r) p
    have v := u.append (ih (x::us) (fun y e => h y (.tail _ e)))
    rw [Nat.add_comm 1] at v
    exact v

theorem lowWalk {d : Nat} (xs us : Bus) (a : Bits) (r : Bank) (h : (buf xs).length ≤ d) :
    Forge.Walk d 7 Low xs.length
      (a::buf xs::[]::buf us::[]::[]::[]::Roster.ticks xs.length::[]::r)
      (a::[]::[]::buf (List.reverseAux xs us)::[]::[]::[]::[false]::[]::r) := by
  induction xs generalizing us with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons x xs ih =>
    let k := Roster.ticks xs.length
    have p := LowOk a (buf us) k (digitsOf x) (buf xs) r (splitBound h).left
    have u := once [a,buf (x::xs),[],buf us,[],[],[]] k ([]::r) p
    have v := u.append (ih (x::us) (splitBound h).right)
    rw [Nat.add_comm 1] at v
    exact v
#print axioms placeWalk
#print axioms lowWalk
end SatReview.Gen.Hist.VM.Splice
