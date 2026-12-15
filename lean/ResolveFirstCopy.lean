import ResolveThird
namespace SatReview.Gen.Hist.VM.Resolve
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def FirstCopy := wipe 9 ;; wipe 10 ;; Start.twin 1 9 ;; Start.advance 1
theorem FirstCopyOk {d : Nat} (i : Nat) (g c z w t s x y : Bits) (r : Bank)
    (hi : K (i+1) ≤ d) (hx : x.length ≤ d) (hb : y.length ≤ d) :
    Good d FirstCopy (g::valKey i::c::z::w::[]::t::[]::s::x::y::r)
      (g::valKey (i+1)::c::z::w::[]::t::[]::s::valKey i::[]::r) := by
  have h0 := clearAt [g,valKey i,c,z,w,[],t,[],s] (x) (y::r) (hx)
  have h1 := clearAt [g,valKey i,c,z,w,[],t,[],s,[]] (y) (r) (hb)
  have h2 := twinOk (i:=0) (j:=8) (F:=fun U V => U::c::z::w::[]::t::[]::s::V::[]::r)
    ⟨fun V => ⟨[],c::z::w::[]::t::[]::s::V::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,c,z,w,[],t,[],s],[]::r,rfl,fun _ => rfl⟩⟩
    (valKey i) (g) (keyShort (Start.earlier hi))
  have h3 := advanceOk (i:=i) (hi) [g] (c::z::w::[]::t::[]::s::valKey i::[]::r)
  exact h0.next (h1.next (h2.next (h3)))
#print axioms FirstCopyOk
end SatReview.Gen.Hist.VM.Resolve
