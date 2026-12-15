import TileSave
namespace SatReview.Gen.Hist.VM.Tile
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Row := fetch 5 2 ;; Start.twin 6 7
theorem RowOk {d : Nat} (g i u x s b : Bits) (r : Bank)
    (p : x.length ≤ d) (q : b.length ≤ d) :
    Good d Row (g::i::[]::[]::u::(packetWord x s)::b::[]::r)
      (g::i::x::[]::u::s::b::b::r) := by
  have h0 := fetchAt (i:=5) (j:=2) (F:=fun U V => g::i::V::[]::u::U::b::[]::r)
    ⟨fun V => ⟨[g,i,V,[],u],b::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::u::U::b::[]::r,rfl,fun _ => rfl⟩⟩ (x) (s) (p)
  have h1 := twinOk (i:=5) (j:=6) (F:=fun U V => i::x::[]::u::s::U::V::r)
    ⟨fun V => ⟨[i,x,[],u,s],V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,x,[],u,s,U],r,rfl,fun _ => rfl⟩⟩
    (b) (g) (q)
  exact h0.next (h1)
#print axioms RowOk
end SatReview.Gen.Hist.VM.Tile
