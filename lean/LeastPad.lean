import LeastSelect
namespace SatReview.Gen.Hist.VM.Least
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Pad := Start.twin 16 7 ;; Start.twin 17 13 ;; spill 15 12 ;; put 12 true
theorem PadOk {d : Nat} (m z o t : Bits) (r : Bank)
    (l : z.length ≤ d) (p : o.length ≤ d) (q : t.length ≤ d) :
    Good d Pad ([]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::m::[]::[]::z::o::t::r)
      ([]::[]::[]::[]::[]::[]::[]::o::[]::[]::[]::[]::(true::(packetWord z m))::t::[]::z::o::t::r) := by
  have h0 := twinOk (i:=15) (j:=6) (F:=fun U V => []::[]::[]::[]::[]::[]::V::[]::[]::[]::[]::m::[]::[]::z::U::t::r)
    ⟨fun V => ⟨[[],[],[],[],[],[],V,[],[],[],[],m,[],[],z],t::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[],[],[],[]],[]::[]::[]::[]::m::[]::[]::z::U::t::r,rfl,fun _ => rfl⟩⟩
    (o) ([]) (p)
  have h1 := twinOk (i:=16) (j:=12) (F:=fun U V => []::[]::[]::[]::[]::[]::o::[]::[]::[]::[]::m::V::[]::z::o::U::r)
    ⟨fun V => ⟨[[],[],[],[],[],[],o,[],[],[],[],m,V,[],z,o],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[],[],[],[],o,[],[],[],[],m],[]::z::o::U::r,rfl,fun _ => rfl⟩⟩
    (t) ([]) (q)
  have h2 := saveAt (i:=15) (j:=12) (F:=fun U V => []::[]::[]::[]::[]::[]::[]::o::[]::[]::[]::[]::V::t::[]::U::o::t::r)
    ⟨fun V => ⟨[[],[],[],[],[],[],[],o,[],[],[],[],V,t,[]],o::t::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[],[],[],[],[],o,[],[],[],[]],t::[]::U::o::t::r,rfl,fun _ => rfl⟩⟩ (z) (m) (l)
  have h3 := write d [[],[],[],[],[],[],[],o,[],[],[],[]] ((packetWord z m)) (t::[]::z::o::t::r) true
  exact h0.next (h1.next (h2.next (h3)))
#print axioms PadOk
end SatReview.Gen.Hist.VM.Least
