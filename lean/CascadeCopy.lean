import CascadeShift
namespace SatReview.Gen.Hist.VM.Cascade
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def CopyCode := spill 4 2 ;; wipe 4 ;; fetch 2 6 ;; put 4 false
def Copy : Flow.Piece := ⟨CopyCode.code,Forge.price CopyCode⟩
def CopyInput (g i o : Bits) (r : Bank) :=
  g::i::[]::[]::o::[]::[]::r
theorem CopyOk (g i o : Bits) (r : Bank) :
    Executes Copy (CopyInput g i o r)
      (g::i::[]::[]::(false::[])::[]::o::r) := by
  let bank0 := CopyInput g i o r
  let d := Flow.mass bank0
  have leno : o.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=CopyCode)
  have h0 := saveAt (i:=4) (j:=2) (F:=fun U V => g::i::V::[]::U::[]::[]::r)
    ⟨fun V => ⟨[g,i,V,[]],[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::U::[]::[]::r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  have h1 := clearAt [g,i,packetWord (o) ([]),[]] (o) ([]::[]::r) (leno)
  have h2 := fetchAt (i:=2) (j:=6) (F:=fun U V => g::i::U::[]::[]::[]::V::r)
    ⟨fun V => ⟨[g,i],[]::[]::[]::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],[],[]],r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  have h3 := write d [g,i,[],[]] ([]) ([]::o::r) false
  exact h0.next (h1.next (h2.next (h3)))
#print axioms CopyOk
end SatReview.Gen.Hist.VM.Cascade
