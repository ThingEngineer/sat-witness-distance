import RebuildDevice
namespace SatReview.Gen.Hist.VM.Unroll
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Store := fetch 29 2 ;; spill 2 1 ;; wipe 2 ;; put 3 true
theorem StoreOk {d : Nat} (q acc k j g i z o x m f v t : Bits) (r : Bank)
    (hv : v.length ≤ d) :
    Good d Store (q::acc::[]::k::[]::[]::[]::j::[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::packetWord v t::r)
      (q::packetWord (v) (acc)::[]::(true::k)::[]::[]::[]::j::[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::t::r) := by
  have h0 := fetchAt (i:=29) (j:=2) (F:=fun U V => q::acc::V::k::[]::[]::[]::j::[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::U::r)
    ⟨fun V => ⟨[q,acc,V,k,[],[],[],j,[],[],g,i,z,o,[],[],[],x,m,[],[],[],[],[],[],[],[],[],f],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[q,acc],k::[]::[]::[]::j::[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::U::r,rfl,fun _ => rfl⟩⟩ (v) (t) (hv)
  have h1 := saveAt (i:=2) (j:=1) (F:=fun U V => q::V::U::k::[]::[]::[]::j::[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::t::r)
    ⟨fun V => ⟨[q,V],k::[]::[]::[]::j::[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::t::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[q],U::k::[]::[]::[]::j::[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::t::r,rfl,fun _ => rfl⟩⟩ (v) (acc) (hv)
  have h2 := clearAt [q,packetWord (v) (acc)] (v) (k::[]::[]::[]::j::[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::t::r) (hv)
  have h3 := write d [q,packetWord (v) (acc),[]] (k) ([]::[]::[]::j::[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::t::r) true
  exact h0.next (h1.next (h2.next (h3)))
#print axioms StoreOk
end SatReview.Gen.Hist.VM.Unroll
