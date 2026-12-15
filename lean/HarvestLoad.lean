import HarvestSize
namespace SatReview.Gen.Hist.VM.Harvest
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def LoadCode := spill 0 2 ;; wipe 0 ;; fetch 2 18 ;; spill 7 2 ;; wipe 7 ;; fetch 2 20
def Load : Flow.Piece := ⟨LoadCode.code,Forge.price LoadCode⟩
def LoadInput (z l p k y : Bits) (r : Bank) :=
  z::[]::[]::[]::[]::[]::[]::l::[]::[]::[]::[]::[]::[]::p::k::y::[]::[]::[]::[]::r
theorem LoadOk (z l p k y : Bits) (r : Bank) :
    Executes Load (LoadInput z l p k y r)
      ([]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::p::k::y::[]::z::[]::l::r) := by
  let bank0 := LoadInput z l p k y r
  let d := Flow.mass bank0
  have lenz : z.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenl : l.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=LoadCode)
  have h0 := saveAt (i:=0) (j:=2) (F:=fun U V => U::[]::V::[]::[]::[]::[]::l::[]::[]::[]::[]::[]::[]::p::k::y::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[],[]::V::[]::[]::[]::[]::l::[]::[]::[]::[]::[]::[]::p::k::y::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,[]],[]::[]::[]::[]::l::[]::[]::[]::[]::[]::[]::p::k::y::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  have h1 := clearAt [] (z) ([]::packetWord (z) ([])::[]::[]::[]::[]::l::[]::[]::[]::[]::[]::[]::p::k::y::[]::[]::[]::[]::r) (lenz)
  have h2 := fetchAt (i:=2) (j:=18) (F:=fun U V => []::[]::U::[]::[]::[]::[]::l::[]::[]::[]::[]::[]::[]::p::k::y::[]::V::[]::[]::r)
    ⟨fun V => ⟨[[],[]],[]::[]::[]::[]::l::[]::[]::[]::[]::[]::[]::p::k::y::[]::V::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],[],[],[],l,[],[],[],[],[],[],p,k,y,[]],[]::[]::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  have h3 := saveAt (i:=7) (j:=2) (F:=fun U V => []::[]::V::[]::[]::[]::[]::U::[]::[]::[]::[]::[]::[]::p::k::y::[]::z::[]::[]::r)
    ⟨fun V => ⟨[[],[],V,[],[],[],[]],[]::[]::[]::[]::[]::[]::p::k::y::[]::z::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::[]::[]::U::[]::[]::[]::[]::[]::[]::p::k::y::[]::z::[]::[]::r,rfl,fun _ => rfl⟩⟩ (l) ([]) (lenl)
  have h4 := clearAt [[],[],packetWord (l) ([]),[],[],[],[]] (l) ([]::[]::[]::[]::[]::[]::p::k::y::[]::z::[]::[]::r) (lenl)
  have h5 := fetchAt (i:=2) (j:=20) (F:=fun U V => []::[]::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::p::k::y::[]::z::[]::V::r)
    ⟨fun V => ⟨[[],[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::p::k::y::[]::z::[]::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],[],[],[],[],[],[],[],[],[],[],p,k,y,[],z,[]],r,rfl,fun _ => rfl⟩⟩ (l) ([]) (lenl)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5)))))
#print axioms LoadOk
end SatReview.Gen.Hist.VM.Harvest
