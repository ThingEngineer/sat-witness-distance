import BypassMid
namespace SatReview.Gen.Hist.VM.Bypass
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask SatReview.Gen.Hist.VM.Roster
def Last := wipe 2 ;; Start.twin 16 2 ;; wipe 10 ;; wipe 14 ;; Start.twin 18 14 ;; Start.twin 19 15
theorem LastOk {d : Nat} (g i c z o n x y k u v m : Bits) (r : Bank)
    (hc : c.length ≤ d) (hk : k.length ≤ d) (hn : n.length ≤ d)
    (hy : y.length ≤ d) (hv : v.length ≤ d) (hm : m.length ≤ d) :
    Good d Last (g::i::c::[]::z::o::[]::[]::[]::[]::n::[]::x::[]::y::[]::k::u::v::m::r)
      (g::i::k::[]::z::o::[]::[]::[]::[]::[]::[]::x::[]::v::m::k::u::v::m::r) := by
  have h0 := clearAt [g,i] (c) ([]::z::o::[]::[]::[]::[]::n::[]::x::[]::y::[]::k::u::v::m::r) (hc)
  have h1 := twinOk (i:=15) (j:=1) (F:=fun U V => i::V::[]::z::o::[]::[]::[]::[]::n::[]::x::[]::y::[]::U::u::v::m::r)
    ⟨fun V => ⟨[i,V,[],z,o,[],[],[],[],n,[],x,[],y,[]],u::v::m::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i],[]::z::o::[]::[]::[]::[]::n::[]::x::[]::y::[]::U::u::v::m::r,rfl,fun _ => rfl⟩⟩
    (k) (g) (hk)
  have h2 := clearAt [g,i,k,[],z,o,[],[],[],[]] (n) ([]::x::[]::y::[]::k::u::v::m::r) (hn)
  have h3 := clearAt [g,i,k,[],z,o,[],[],[],[],[],[],x,[]] (y) ([]::k::u::v::m::r) (hy)
  have h4 := twinOk (i:=17) (j:=13) (F:=fun U V => i::k::[]::z::o::[]::[]::[]::[]::[]::[]::x::[]::V::[]::k::u::U::m::r)
    ⟨fun V => ⟨[i,k,[],z,o,[],[],[],[],[],[],x,[],V,[],k,u],m::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,k,[],z,o,[],[],[],[],[],[],x,[]],[]::k::u::U::m::r,rfl,fun _ => rfl⟩⟩
    (v) (g) (hv)
  have h5 := twinOk (i:=18) (j:=14) (F:=fun U V => i::k::[]::z::o::[]::[]::[]::[]::[]::[]::x::[]::v::V::k::u::v::U::r)
    ⟨fun V => ⟨[i,k,[],z,o,[],[],[],[],[],[],x,[],v,V,k,u,v],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,k,[],z,o,[],[],[],[],[],[],x,[],v],k::u::v::U::r,rfl,fun _ => rfl⟩⟩
    (m) (g) (hm)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5)))))
#print axioms LastOk
end SatReview.Gen.Hist.VM.Bypass
