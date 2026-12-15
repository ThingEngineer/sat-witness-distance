import ForwardRetain
namespace SatReview.Gen.Hist.VM.Forward
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def RestoreCode := wipe 11 ;; spill 14 2 ;; wipe 14 ;; fetch 2 0 ;; spill 4 2 ;; wipe 4 ;; fetch 2 14
def Restore : Flow.Piece := ⟨RestoreCode.code,Forge.price RestoreCode⟩
def RestoreInput (s o g : Bits) (r : Bank) :=
  []::[]::[]::[]::s::[]::[]::[]::[]::[]::[]::o::[]::[]::g::r
theorem RestoreOk (s o g : Bits) (r : Bank) :
    Executes Restore (RestoreInput s o g r)
      (g::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::s::r) := by
  let bank0 := RestoreInput s o g r
  let d := Flow.mass bank0
  have leno : o.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leng : g.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lens : s.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=RestoreCode)
  have h0 := clearAt [[],[],[],[],s,[],[],[],[],[],[]] (o) ([]::[]::g::r) (leno)
  have h1 := saveAt (i:=14) (j:=2) (F:=fun U V => []::[]::V::[]::s::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::r)
    ⟨fun V => ⟨[[],[],V,[],s,[],[],[],[],[],[],[],[],[]],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::s::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::r,rfl,fun _ => rfl⟩⟩ (g) ([]) (leng)
  have h2 := clearAt [[],[],packetWord (g) ([]),[],s,[],[],[],[],[],[],[],[],[]] (g) (r) (leng)
  have h3 := fetchAt (i:=2) (j:=0) (F:=fun U V => V::[]::U::[]::s::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[V,[]],[]::s::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[],[]::U::[]::s::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (g) ([]) (leng)
  have h4 := saveAt (i:=4) (j:=2) (F:=fun U V => g::[]::V::[]::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[g,[],V,[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,[]],[]::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (s) ([]) (lens)
  have h5 := clearAt [g,[],packetWord (s) ([]),[]] (s) ([]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r) (lens)
  have h6 := fetchAt (i:=2) (j:=14) (F:=fun U V => g::[]::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::V::r)
    ⟨fun V => ⟨[g,[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,[],U,[],[],[],[],[],[],[],[],[],[],[]],r,rfl,fun _ => rfl⟩⟩ (s) ([]) (lens)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6))))))
#print axioms RestoreOk
end SatReview.Gen.Hist.VM.Forward
