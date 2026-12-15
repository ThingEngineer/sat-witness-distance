import PatchOutcome
namespace SatReview.Gen.Hist.VM.Patch
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def SaveCode := spill 0 6 ;; fetch 6 4 ;; spill 17 6 ;; wipe 17 ;; fetch 6 2
def Save : Flow.Piece := ⟨SaveCode.code,Forge.price SaveCode⟩
def SaveInput (x b : Bits) (r : Bank) :=
  x::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::b::r
theorem SaveOk (x b : Bits) (r : Bank) :
    Executes Save (SaveInput x b r)
      (x::[]::b::[]::x::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r) := by
  let bank0 := SaveInput x b r
  let d := Flow.mass bank0
  have lenx : x.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenb : b.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=SaveCode)
  have h0 := saveAt (i:=0) (j:=6) (F:=fun U V => U::[]::[]::[]::[]::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::b::r)
    ⟨fun V => ⟨[],[]::[]::[]::[]::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::b::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,[],[],[],[],[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::b::r,rfl,fun _ => rfl⟩⟩ (x) ([]) (lenx)
  have h1 := fetchAt (i:=6) (j:=4) (F:=fun U V => x::[]::[]::[]::V::[]::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::b::r)
    ⟨fun V => ⟨[x,[],[],[],V,[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::b::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[x,[],[],[]],[]::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::b::r,rfl,fun _ => rfl⟩⟩ (x) ([]) (lenx)
  have h2 := saveAt (i:=17) (j:=6) (F:=fun U V => x::[]::[]::[]::x::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::r)
    ⟨fun V => ⟨[x,[],[],[],x,[],V,[],[],[],[],[],[],[],[],[],[]],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[x,[],[],[],x,[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::r,rfl,fun _ => rfl⟩⟩ (b) ([]) (lenb)
  have h3 := clearAt [x,[],[],[],x,[],packetWord (b) ([]),[],[],[],[],[],[],[],[],[],[]] (b) (r) (lenb)
  have h4 := fetchAt (i:=6) (j:=2) (F:=fun U V => x::[]::V::[]::x::[]::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[x,[],V,[],x,[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[x,[]],[]::x::[]::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (b) ([]) (lenb)
  exact h0.next (h1.next (h2.next (h3.next (h4))))
#print axioms SaveOk
end SatReview.Gen.Hist.VM.Patch
