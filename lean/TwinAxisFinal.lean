import TwinAxisPair
namespace SatReview.Gen.Hist.VM.TwinAxis
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def FinalCode := spill 4 2 ;; wipe 4 ;; fetch 2 12
def Final : Flow.Piece := ⟨FinalCode.code,Forge.price FinalCode⟩
def FinalInput (g i u : Bits) (r : Bank) :=
  g::i::[]::[]::u::[]::[]::[]::[]::[]::[]::[]::[]::r
theorem FinalOk (g i u : Bits) (r : Bank) :
    Executes Final (FinalInput g i u r)
      (g::i::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::u::r) := by
  let bank0 := FinalInput g i u r
  let size0 := Flow.mass bank0
  have lenu : u.length ≤ size0 := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=FinalCode)
  have h0 := saveAt (i:=4) (j:=2) (F:=fun U V => g::i::V::[]::U::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[g,i,V,[]],[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::U::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (u) ([]) (lenu)
  have h1 := clearAt [g,i,packetWord (u) ([]),[]] (u) ([]::[]::[]::[]::[]::[]::[]::[]::r) (lenu)
  have h2 := fetchAt (i:=2) (j:=12) (F:=fun U V => g::i::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::V::r)
    ⟨fun V => ⟨[g,i],[]::[]::[]::[]::[]::[]::[]::[]::[]::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],[],[],[],[],[],[],[],[]],r,rfl,fun _ => rfl⟩⟩ (u) ([]) (lenu)
  exact h0.next (h1.next (h2))
#print axioms FinalOk
end SatReview.Gen.Hist.VM.TwinAxis
