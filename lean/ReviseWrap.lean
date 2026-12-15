import ReviseAlign
namespace SatReview.Gen.Hist.VM.Revise
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def WrapCode := spill 0 7 ;; wipe 0 ;; put 7 true ;; spill 1 7 ;; wipe 1 ;; wipe 5
def Wrap : Flow.Piece := ⟨WrapCode.code,Forge.price WrapCode⟩
def WrapInput (q n c z : Bits) (r : Bank) :=
  q::n::[]::[]::[]::c::[]::z::r
theorem WrapOk (q n c z : Bits) (r : Bank) :
    Executes Wrap (WrapInput q n c z r)
      ([]::[]::[]::[]::[]::[]::[]::packetWord (n) ((true::packetWord (q) (z)))::r) := by
  let bank0 := WrapInput q n c z r
  let d := Flow.mass bank0
  have lenq : q.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenn : n.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenc : c.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=WrapCode)
  have h0 := saveAt (i:=0) (j:=7) (F:=fun U V => U::n::[]::[]::[]::c::[]::V::r)
    ⟨fun V => ⟨[],n::[]::[]::[]::c::[]::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,n,[],[],[],c,[]],r,rfl,fun _ => rfl⟩⟩ (q) (z) (lenq)
  have h1 := clearAt [] (q) (n::[]::[]::[]::c::[]::packetWord (q) (z)::r) (lenq)
  have h2 := write d [[],n,[],[],[],c,[]] (packetWord (q) (z)) (r) true
  have h3 := saveAt (i:=1) (j:=7) (F:=fun U V => []::U::[]::[]::[]::c::[]::V::r)
    ⟨fun V => ⟨[[]],[]::[]::[]::c::[]::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],U,[],[],[],c,[]],r,rfl,fun _ => rfl⟩⟩ (n) ((true::packetWord (q) (z))) (lenn)
  have h4 := clearAt [[]] (n) ([]::[]::[]::c::[]::packetWord (n) ((true::packetWord (q) (z)))::r) (lenn)
  have h5 := clearAt [[],[],[],[],[]] (c) ([]::packetWord (n) ((true::packetWord (q) (z)))::r) (lenc)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5)))))
#print axioms WrapOk
end SatReview.Gen.Hist.VM.Revise
