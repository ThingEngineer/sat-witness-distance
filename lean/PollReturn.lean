import PollGenerate
namespace SatReview.Gen.Hist.VM.Poll
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def ReturnCode := spill 8 1 ;; wipe 8 ;; fetch 1 2 ;; spill 9 1 ;; wipe 9 ;; fetch 1 3
def Return : Flow.Piece := ⟨ReturnCode.code,Forge.price ReturnCode⟩
def ReturnInput (p m l h : Bits) (r : Bank) :=
  []::[]::[]::[]::p::m::[]::[]::l::h::r
theorem ReturnOk (p m l h : Bits) (r : Bank) :
    Executes Return (ReturnInput p m l h r)
      ([]::[]::l::h::p::m::[]::[]::[]::[]::r) := by
  let bank0 := ReturnInput p m l h r
  let d := Flow.mass bank0
  have lenl : l.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenh : h.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=ReturnCode)
  have h0 := saveAt (i:=8) (j:=1) (F:=fun U V => []::V::[]::[]::p::m::[]::[]::U::h::r)
    ⟨fun V => ⟨[[],V,[],[],p,m,[],[]],h::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[]],[]::[]::p::m::[]::[]::U::h::r,rfl,fun _ => rfl⟩⟩ (l) ([]) (lenl)
  have h1 := clearAt [[],packetWord (l) ([]),[],[],p,m,[],[]] (l) (h::r) (lenl)
  have h2 := fetchAt (i:=1) (j:=2) (F:=fun U V => []::U::V::[]::p::m::[]::[]::[]::h::r)
    ⟨fun V => ⟨[[]],V::[]::p::m::[]::[]::[]::h::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],U],[]::p::m::[]::[]::[]::h::r,rfl,fun _ => rfl⟩⟩ (l) ([]) (lenl)
  have h3 := saveAt (i:=9) (j:=1) (F:=fun U V => []::V::l::[]::p::m::[]::[]::[]::U::r)
    ⟨fun V => ⟨[[],V,l,[],p,m,[],[],[]],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[]],l::[]::p::m::[]::[]::[]::U::r,rfl,fun _ => rfl⟩⟩ (h) ([]) (lenh)
  have h4 := clearAt [[],packetWord (h) ([]),l,[],p,m,[],[],[]] (h) (r) (lenh)
  have h5 := fetchAt (i:=1) (j:=3) (F:=fun U V => []::U::l::V::p::m::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[[]],l::V::p::m::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],U,l],p::m::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (h) ([]) (lenh)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5)))))
#print axioms ReturnOk
end SatReview.Gen.Hist.VM.Poll
