import MaskColumn
namespace SatReview.Gen.Hist.VM.Mask
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy
def setup := Start.twin 10 5 ;; Start.twin 14 7 ;; Start.twin 15 9 ;; Start.twin 16 12

theorem setupOk {d : Nat} (i : Nat) (g t m v c h y : Bits) (r : Bank)
    (ht : t.length ≤ d) (hc : c.length ≤ d) (hh : h.length ≤ d) (hy : y.length ≤ d) :
    Good d setup (g::evenKey i::[]::[]::[]::[]::[]::[]::[]::[]::t::m::[]::v::c::h::y::r) (g::evenKey i::[]::[]::[]::t::[]::c::[]::h::t::m::y::v::c::h::y::r) := by
  have h0 := twinOk (i:=9) (j:=4) (F:=fun U V => evenKey i::[]::[]::[]::V::[]::[]::[]::[]::U::m::[]::v::c::h::y::r)
    ⟨fun V => ⟨[evenKey i,[],[],[],V,[],[],[],[]],m::[]::v::c::h::y::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[evenKey i,[],[],[]],[]::[]::[]::[]::U::m::[]::v::c::h::y::r,rfl,fun _ => rfl⟩⟩
    (t) (g) (ht)
  have h1 := twinOk (i:=13) (j:=6) (F:=fun U V => evenKey i::[]::[]::[]::t::[]::V::[]::[]::t::m::[]::v::U::h::y::r)
    ⟨fun V => ⟨[evenKey i,[],[],[],t,[],V,[],[],t,m,[],v],h::y::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[evenKey i,[],[],[],t,[]],[]::[]::t::m::[]::v::U::h::y::r,rfl,fun _ => rfl⟩⟩
    (c) (g) (hc)
  have h2 := twinOk (i:=14) (j:=8) (F:=fun U V => evenKey i::[]::[]::[]::t::[]::c::[]::V::t::m::[]::v::c::U::y::r)
    ⟨fun V => ⟨[evenKey i,[],[],[],t,[],c,[],V,t,m,[],v,c],y::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[evenKey i,[],[],[],t,[],c,[]],t::m::[]::v::c::U::y::r,rfl,fun _ => rfl⟩⟩
    (h) (g) (hh)
  have h3 := twinOk (i:=15) (j:=11) (F:=fun U V => evenKey i::[]::[]::[]::t::[]::c::[]::h::t::m::V::v::c::h::U::r)
    ⟨fun V => ⟨[evenKey i,[],[],[],t,[],c,[],h,t,m,V,v,c,h],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[evenKey i,[],[],[],t,[],c,[],h,t,m],v::c::h::U::r,rfl,fun _ => rfl⟩⟩
    (y) (g) (hy)
  exact h0.next (h1.next (h2.next (h3)))
#print axioms setupOk
end SatReview.Gen.Hist.VM.Mask
