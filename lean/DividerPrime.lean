import DividerLoop
namespace SatReview.Gen.Hist.VM.Divider
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def primeBit := spill 4 11 ;; put 21 true
theorem primeBitOk {d : Nat} (g i z o u s m b v w : Bits) (r : Bank) (hz : z.length ≤ d) :
    Good d primeBit (g::i::[]::[]::z::o::[]::[]::[]::[]::[]::u::[]::[]::[]::[]::[]::s::m::b::v::w::r) (g::i::[]::[]::z::o::[]::[]::[]::[]::[]::packetWord (z) (u)::[]::[]::[]::[]::[]::s::m::b::v::(true::w)::r) := by
  have h0 := saveAt (i:=4) (j:=11) (F:=fun U V => g::i::[]::[]::U::o::[]::[]::[]::[]::[]::V::[]::[]::[]::[]::[]::s::m::b::v::w::r)
    ⟨fun V => ⟨[g,i,[],[]],o::[]::[]::[]::[]::[]::V::[]::[]::[]::[]::[]::s::m::b::v::w::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,[],[],U,o,[],[],[],[],[]],[]::[]::[]::[]::[]::s::m::b::v::w::r,rfl,fun _ => rfl⟩⟩ (z) (u) (hz)
  have h1 := write d [g,i,[],[],z,o,[],[],[],[],[],packetWord (z) (u),[],[],[],[],[],s,m,b,v] (w) (r) true
  exact h0.next (h1)
#print axioms primeBitOk
end SatReview.Gen.Hist.VM.Divider
