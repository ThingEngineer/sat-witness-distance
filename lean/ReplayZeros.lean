import ReplaySendB
namespace SatReview.Gen.Hist.VM.Replay
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Zeros := spill 12 17 ;; spill 12 17
theorem ZerosOk {d : Nat} (j g i z o x m f u : Bits) (r : Bank)
    (hz : z.length ≤ d) :
    Good d Zeros ([]::[]::[]::[]::[]::[]::[]::j::[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r)
      ([]::[]::[]::[]::[]::[]::[]::j::[]::[]::g::i::z::o::[]::[]::[]::packetWord (z) (packetWord (z) (x))::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r) := by
  have h0 := saveAt (i:=12) (j:=17) (F:=fun U V => []::[]::[]::[]::[]::[]::[]::j::[]::[]::g::i::U::o::[]::[]::[]::V::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r)
    ⟨fun V => ⟨[[],[],[],[],[],[],[],j,[],[],g,i],o::[]::[]::[]::V::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[],[],[],[],[],j,[],[],g,i,U,o,[],[],[]],m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩⟩ (z) (x) (hz)
  have h1 := saveAt (i:=12) (j:=17) (F:=fun U V => []::[]::[]::[]::[]::[]::[]::j::[]::[]::g::i::U::o::[]::[]::[]::V::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r)
    ⟨fun V => ⟨[[],[],[],[],[],[],[],j,[],[],g,i],o::[]::[]::[]::V::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[],[],[],[],[],j,[],[],g,i,U,o,[],[],[]],m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩⟩ (z) (packetWord (z) (x)) (hz)
  exact h0.next (h1)
#print axioms ZerosOk
end SatReview.Gen.Hist.VM.Replay
