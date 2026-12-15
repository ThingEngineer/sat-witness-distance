import AttemptRun
namespace SatReview.Gen.Hist.VM.Attempt
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def RestoreCode := spill 7 6 ;; wipe 7 ;; fetch 6 2 ;; spill 8 6 ;; wipe 8 ;; fetch 6 4
def Restore : Flow.Piece := ⟨RestoreCode.code,Forge.price RestoreCode⟩
def RestoreInput (z w x : Bits) (r : Bank) :=
  []::[]::[]::[]::[]::[]::[]::z::w::x::r
theorem RestoreOk (z w x : Bits) (r : Bank) :
    Executes Restore (RestoreInput z w x r)
      ([]::[]::z::[]::w::[]::[]::[]::[]::x::r) := by
  let bank0 := RestoreInput z w x r
  let d := Flow.mass bank0
  have lenz : z.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenw : w.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=RestoreCode)
  have h0 := saveAt (i:=7) (j:=6) (F:=fun U V => []::[]::[]::[]::[]::[]::V::U::w::x::r)
    ⟨fun V => ⟨[[],[],[],[],[],[],V],w::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[],[],[],[]],U::w::x::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  have h1 := clearAt [[],[],[],[],[],[],packetWord (z) ([])] (z) (w::x::r) (lenz)
  have h2 := fetchAt (i:=6) (j:=2) (F:=fun U V => []::[]::V::[]::[]::[]::U::[]::w::x::r)
    ⟨fun V => ⟨[[],[],V,[],[],[]],[]::w::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::[]::U::[]::w::x::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  have h3 := saveAt (i:=8) (j:=6) (F:=fun U V => []::[]::z::[]::[]::[]::V::[]::U::x::r)
    ⟨fun V => ⟨[[],[],z,[],[],[],V,[]],x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],z,[],[],[]],[]::U::x::r,rfl,fun _ => rfl⟩⟩ (w) ([]) (lenw)
  have h4 := clearAt [[],[],z,[],[],[],packetWord (w) ([]),[]] (w) (x::r) (lenw)
  have h5 := fetchAt (i:=6) (j:=4) (F:=fun U V => []::[]::z::[]::V::[]::U::[]::[]::x::r)
    ⟨fun V => ⟨[[],[],z,[],V,[]],[]::[]::x::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],z,[]],[]::U::[]::[]::x::r,rfl,fun _ => rfl⟩⟩ (w) ([]) (lenw)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5)))))
#print axioms RestoreOk
end SatReview.Gen.Hist.VM.Attempt
