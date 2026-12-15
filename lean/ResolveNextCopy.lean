import ResolveFirstCopy
namespace SatReview.Gen.Hist.VM.Resolve
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def NextCopy := wipe 9 ;; wipe 6 ;; Start.twin 1 9 ;; Start.advance 1
theorem NextCopyOk {d : Nat} (i : Nat) (g c z w u s x : Bits) (r : Bank)
    (hi : K (i+1) ≤ d) (hx : x.length ≤ d) (hb : u.length ≤ d) :
    Good d NextCopy (g::valKey i::c::z::w::[]::u::[]::s::x::[]::r)
      (g::valKey (i+1)::c::z::w::[]::[]::[]::s::valKey i::[]::r) := by
  have h0 := clearAt [g,valKey i,c,z,w,[],u,[],s] (x) ([]::r) (hx)
  have h1 := clearAt [g,valKey i,c,z,w,[]] (u) ([]::s::[]::[]::r) (hb)
  have h2 := twinOk (i:=0) (j:=8) (F:=fun U V => U::c::z::w::[]::[]::[]::s::V::[]::r)
    ⟨fun V => ⟨[],c::z::w::[]::[]::[]::s::V::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,c,z,w,[],[],[],s],[]::r,rfl,fun _ => rfl⟩⟩
    (valKey i) (g) (keyShort (Start.earlier hi))
  have h3 := advanceOk (i:=i) (hi) [g] (c::z::w::[]::[]::[]::s::valKey i::[]::r)
  exact h0.next (h1.next (h2.next (h3)))
#print axioms NextCopyOk
end SatReview.Gen.Hist.VM.Resolve
