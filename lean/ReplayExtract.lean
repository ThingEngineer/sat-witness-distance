import ReplayDevice
namespace SatReview.Gen.Hist.VM.Replay
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Extract := fetch 12 2 ;; wipe 2
theorem ExtractOk {d : Nat} (g i z o f v u b j : Bits) (r : Bank)
    (hv : v.length ≤ d) :
    Good d Extract (g::i::[]::[]::z::o::[]::[]::[]::[]::[]::f::packetWord v u::[]::b::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
      (g::i::[]::[]::z::o::[]::[]::[]::[]::[]::f::u::[]::b::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r) := by
  have h0 := fetchAt (i:=12) (j:=2) (F:=fun U V => g::i::V::[]::z::o::[]::[]::[]::[]::[]::f::U::[]::b::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[g,i,V,[],z,o,[],[],[],[],[],f],[]::b::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::z::o::[]::[]::[]::[]::[]::f::U::[]::b::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (v) (u) (hv)
  have h1 := clearAt [g,i] (v) ([]::z::o::[]::[]::[]::[]::[]::f::u::[]::b::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r) (hv)
  exact h0.next (h1)
#print axioms ExtractOk
end SatReview.Gen.Hist.VM.Replay
