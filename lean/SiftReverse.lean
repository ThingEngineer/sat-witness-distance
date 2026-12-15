import SiftScan
namespace SatReview.Gen.Hist.VM.Sift
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def pop := fetch 3 1 ;; spill 1 5 ;; put 5 true ;; wipe 1
def state (t c z : Bits) (r : Bank) := []::[]::[]::t::c::z::r
theorem one {d i : Nat} (l : i ≤ d) (t c z : Bits) (r : Bank) :
    Forge.Walk d 3 Sift.pop 1 (state (true::putNumber i t) c z r)
      (state t c (true::putNumber i z) r) := by
  let x := Forge.binary i
  have h := Nat.le_trans (binSize i) l
  have a := fetchAt (i:=3) (j:=1) (F:=fun U V => []::V::[]::U::c::z::r)
    ⟨fun V => ⟨[[],V,[]],c::z::r,rfl,fun _ => rfl⟩,
      fun U => ⟨[[]],[]::U::c::z::r,rfl,fun _ => rfl⟩⟩ x t h
  have b := saveAt (i:=1) (j:=5) (F:=fun U V => []::U::[]::t::c::V::r)
    ⟨fun V => ⟨[[]],[]::t::c::V::r,rfl,fun _ => rfl⟩,
      fun U => ⟨[[],U,[],t,c],r,rfl,fun _ => rfl⟩⟩ x z h
  have u := Forge.write d [[],x,[],t,c] (putNumber i z) r true
  have v := clearAt [[]] x ([]::t::c::(true::putNumber i z)::r) h
  exact once [[],[],[]] (putNumber i t) (c::z::r) (a.next (b.next (u.next v)))
theorem reverse {d : Nat} (xs : List Nat) (l : fits d xs) (t c z : Bits) (r : Bank) :
    Forge.Walk d 3 Sift.pop xs.length (state (stack xs t) c (false::z) r)
      (state t c (putList putNumber xs z) r) := by
  induction xs generalizing t with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons x xs ih =>
    have a := ih (fun i h => l i (.tail _ h)) (true::putNumber x t)
    exact a.append (one (l x (.head _)) t c (putList putNumber xs z) r)
#print axioms one
#print axioms reverse
end SatReview.Gen.Hist.VM.Sift
