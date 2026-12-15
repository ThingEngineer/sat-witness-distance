import TileLoad
namespace SatReview.Gen.Hist.VM.Tile
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Save := spill 1 4 ;; put 4 true ;; wipe 3
theorem SaveOk {d : Nat} (g i x y u : Bits) (r : Bank)
    (p : i.length ≤ d) (q : y.length ≤ d) :
    Good d Save (g::i::x::y::u::r)
      (g::i::x::[]::(true::(packetWord i u))::r) := by
  have h0 := saveAt (i:=1) (j:=4) (F:=fun U V => g::U::x::y::V::r)
    ⟨fun V => ⟨[g],x::y::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,U,x,y],r,rfl,fun _ => rfl⟩⟩ (i) (u) (p)
  have h1 := write d [g,i,x,y] ((packetWord i u)) (r) true
  have h2 := clearAt [g,i,x] (y) ((true::(packetWord i u))::r) (q)
  exact h0.next (h1.next (h2))
#print axioms SaveOk
end SatReview.Gen.Hist.VM.Tile
