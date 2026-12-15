import TileWrite
namespace SatReview.Gen.Hist.VM.Tile
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Load := fetch 7 3
theorem LoadOk {d : Nat} (g i x u a b y s : Bits) (r : Bank)
    (l : y.length ≤ d) :
    Good d Load (g::i::x::[]::u::a::b::(packetWord y s)::r)
      (g::i::x::y::u::a::b::s::r) := by
  have h0 := fetchAt (i:=7) (j:=3) (F:=fun U V => g::i::x::V::u::a::b::U::r)
    ⟨fun V => ⟨[g,i,x,V,u,a,b],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,x],u::a::b::U::r,rfl,fun _ => rfl⟩⟩ (y) (s) (l)
  exact h0
#print axioms LoadOk
end SatReview.Gen.Hist.VM.Tile
