import CandidatePrepare
namespace SatReview.Gen.Hist.VM.Candidate
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def SaveCode := spill 7 2 ;; wipe 7 ;; fetch 2 1 ;; spill 0 6
def Save : Flow.Piece := ⟨SaveCode.code,Forge.price SaveCode⟩
def SaveInput (w y p n : Bits) (r : Bank) :=
  w::[]::[]::[]::[]::[]::[]::y::[]::[]::[]::[]::[]::[]::p::n::y::r
theorem SaveOk (w y p n : Bits) (r : Bank) :
    Executes Save (SaveInput w y p n r)
      (w::y::[]::[]::[]::[]::packetWord (w) ([])::[]::[]::[]::[]::[]::[]::[]::p::n::y::r) := by
  let bank0 := SaveInput w y p n r
  let d := Flow.mass bank0
  have lenw : w.length ≤ d := Flow.field (x:=bank0) (.head _)
  have leny : y.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=SaveCode)
  have h0 := saveAt (i:=7) (j:=2) (F:=fun U V => w::[]::V::[]::[]::[]::[]::U::[]::[]::[]::[]::[]::[]::p::n::y::r)
    ⟨fun V => ⟨[w,[],V,[],[],[],[]],[]::[]::[]::[]::[]::[]::p::n::y::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[w,[]],[]::[]::[]::[]::U::[]::[]::[]::[]::[]::[]::p::n::y::r,rfl,fun _ => rfl⟩⟩ (y) ([]) (leny)
  have h1 := clearAt [w,[],packetWord (y) ([]),[],[],[],[]] (y) ([]::[]::[]::[]::[]::[]::p::n::y::r) (leny)
  have h2 := fetchAt (i:=2) (j:=1) (F:=fun U V => w::V::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::p::n::y::r)
    ⟨fun V => ⟨[w,V],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::p::n::y::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[w],U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::p::n::y::r,rfl,fun _ => rfl⟩⟩ (y) ([]) (leny)
  have h3 := saveAt (i:=0) (j:=6) (F:=fun U V => U::y::[]::[]::[]::[]::V::[]::[]::[]::[]::[]::[]::[]::p::n::y::r)
    ⟨fun V => ⟨[],y::[]::[]::[]::[]::V::[]::[]::[]::[]::[]::[]::[]::p::n::y::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,y,[],[],[],[]],[]::[]::[]::[]::[]::[]::[]::p::n::y::r,rfl,fun _ => rfl⟩⟩ (w) ([]) (lenw)
  exact h0.next (h1.next (h2.next (h3)))
#print axioms SaveOk
end SatReview.Gen.Hist.VM.Candidate
