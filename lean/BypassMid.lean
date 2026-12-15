import BypassPrepare
namespace SatReview.Gen.Hist.VM.Bypass
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask SatReview.Gen.Hist.VM.Roster
def Mid := Start.twin 2 16 ;; wipe 2 ;; Start.twin 4 2 ;; wipe 10 ;; Start.twin 17 10 ;; wipe 14 ;; Start.twin 19 14 ;; Start.twin 19 15
theorem MidOk {d : Nat} (g i c z o n x y u v m : Bits) (r : Bank)
    (hc : c.length ≤ d) (hz : z.length ≤ d) (hn : n.length ≤ d)
    (hu : u.length ≤ d) (hy : y.length ≤ d) (hm : m.length ≤ d) :
    Good d Mid (g::i::c::[]::z::o::[]::[]::[]::[]::n::[]::x::[]::y::[]::[]::u::v::m::r)
      (g::i::z::[]::z::o::[]::[]::[]::[]::u::[]::x::[]::m::m::c::u::v::m::r) := by
  have h0 := twinOk (i:=1) (j:=15) (F:=fun U V => i::U::[]::z::o::[]::[]::[]::[]::n::[]::x::[]::y::[]::V::u::v::m::r)
    ⟨fun V => ⟨[i],[]::z::o::[]::[]::[]::[]::n::[]::x::[]::y::[]::V::u::v::m::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,U,[],z,o,[],[],[],[],n,[],x,[],y,[]],u::v::m::r,rfl,fun _ => rfl⟩⟩
    (c) (g) (hc)
  have h1 := clearAt [g,i] (c) ([]::z::o::[]::[]::[]::[]::n::[]::x::[]::y::[]::c::u::v::m::r) (hc)
  have h2 := twinOk (i:=3) (j:=1) (F:=fun U V => i::V::[]::U::o::[]::[]::[]::[]::n::[]::x::[]::y::[]::c::u::v::m::r)
    ⟨fun V => ⟨[i,V,[]],o::[]::[]::[]::[]::n::[]::x::[]::y::[]::c::u::v::m::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i],[]::U::o::[]::[]::[]::[]::n::[]::x::[]::y::[]::c::u::v::m::r,rfl,fun _ => rfl⟩⟩
    (z) (g) (hz)
  have h3 := clearAt [g,i,z,[],z,o,[],[],[],[]] (n) ([]::x::[]::y::[]::c::u::v::m::r) (hn)
  have h4 := twinOk (i:=16) (j:=9) (F:=fun U V => i::z::[]::z::o::[]::[]::[]::[]::V::[]::x::[]::y::[]::c::U::v::m::r)
    ⟨fun V => ⟨[i,z,[],z,o,[],[],[],[],V,[],x,[],y,[],c],v::m::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,z,[],z,o,[],[],[],[]],[]::x::[]::y::[]::c::U::v::m::r,rfl,fun _ => rfl⟩⟩
    (u) (g) (hu)
  have h5 := clearAt [g,i,z,[],z,o,[],[],[],[],u,[],x,[]] (y) ([]::c::u::v::m::r) (hy)
  have h6 := twinOk (i:=18) (j:=13) (F:=fun U V => i::z::[]::z::o::[]::[]::[]::[]::u::[]::x::[]::V::[]::c::u::v::U::r)
    ⟨fun V => ⟨[i,z,[],z,o,[],[],[],[],u,[],x,[],V,[],c,u,v],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,z,[],z,o,[],[],[],[],u,[],x,[]],[]::c::u::v::U::r,rfl,fun _ => rfl⟩⟩
    (m) (g) (hm)
  have h7 := twinOk (i:=18) (j:=14) (F:=fun U V => i::z::[]::z::o::[]::[]::[]::[]::u::[]::x::[]::m::V::c::u::v::U::r)
    ⟨fun V => ⟨[i,z,[],z,o,[],[],[],[],u,[],x,[],m,V,c,u,v],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,z,[],z,o,[],[],[],[],u,[],x,[],m],c::u::v::U::r,rfl,fun _ => rfl⟩⟩
    (m) (g) (hm)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7)))))))
#print axioms MidOk
end SatReview.Gen.Hist.VM.Bypass
