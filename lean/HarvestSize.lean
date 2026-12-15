import HarvestMove
namespace SatReview.Gen.Hist.VM.Harvest
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def SizeCode := spill 7 2 ;; wipe 7 ;; fetch 2 15
def Size : Flow.Piece := ⟨SizeCode.code,Forge.price SizeCode⟩
def SizeInput (t k p y : Bits) (r : Bank) :=
  t::[]::[]::[]::[]::[]::[]::k::[]::[]::[]::[]::[]::[]::p::[]::y::r
theorem SizeOk (t k p y : Bits) (r : Bank) :
    Executes Size (SizeInput t k p y r)
      (t::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::p::k::y::r) := by
  let bank0 := SizeInput t k p y r
  let d := Flow.mass bank0
  have lenk : k.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=SizeCode)
  have h0 := saveAt (i:=7) (j:=2) (F:=fun U V => t::[]::V::[]::[]::[]::[]::U::[]::[]::[]::[]::[]::[]::p::[]::y::r)
    ⟨fun V => ⟨[t,[],V,[],[],[],[]],[]::[]::[]::[]::[]::[]::p::[]::y::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[t,[]],[]::[]::[]::[]::U::[]::[]::[]::[]::[]::[]::p::[]::y::r,rfl,fun _ => rfl⟩⟩ (k) ([]) (lenk)
  have h1 := clearAt [t,[],packetWord (k) ([]),[],[],[],[]] (k) ([]::[]::[]::[]::[]::[]::p::[]::y::r) (lenk)
  have h2 := fetchAt (i:=2) (j:=15) (F:=fun U V => t::[]::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::p::V::y::r)
    ⟨fun V => ⟨[t,[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::p::V::y::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[t,[],U,[],[],[],[],[],[],[],[],[],[],[],p],y::r,rfl,fun _ => rfl⟩⟩ (k) ([]) (lenk)
  exact h0.next (h1.next (h2))
#print axioms SizeOk
end SatReview.Gen.Hist.VM.Harvest
