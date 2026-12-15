import UnrollPop
namespace SatReview.Gen.Hist.VM.Unroll
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Head := fetch 29 0 ;; put 3 false
theorem HeadOk {d : Nat} (j g i z o x m f q t : Bits) (r : Bank)
    (hq : q.length ≤ d) :
    Good d Head ([]::[]::[]::[]::[]::[]::[]::j::[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::packetWord q t::r)
      (q::[]::[]::(false::[])::[]::[]::[]::j::[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::t::r) := by
  have h0 := fetchAt (i:=29) (j:=0) (F:=fun U V => V::[]::[]::[]::[]::[]::[]::j::[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::U::r)
    ⟨fun V => ⟨[V,[],[],[],[],[],[],j,[],[],g,i,z,o,[],[],[],x,m,[],[],[],[],[],[],[],[],[],f],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[],[]::[]::[]::[]::[]::[]::j::[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::U::r,rfl,fun _ => rfl⟩⟩ (q) (t) (hq)
  have h1 := write d [q,[],[]] ([]) ([]::[]::[]::j::[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::t::r) false
  exact h0.next (h1)
#print axioms HeadOk
end SatReview.Gen.Hist.VM.Unroll
