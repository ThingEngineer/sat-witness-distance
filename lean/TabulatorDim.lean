import TabulatorRows
namespace SatReview.Gen.Hist.VM.Tabulator
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def DimCode := spill 7 2 ;; wipe 7 ;; fetch 2 18
def Dim : Flow.Piece := ⟨DimCode.code,Forge.price DimCode⟩
def DimInput (y v b w n t : Bits) (r : Bank) :=
  []::y::[]::[]::[]::[]::[]::v::b::w::n::[]::[]::[]::[]::[]::[]::t::[]::[]::[]::[]::[]::[]::r
theorem DimOk (y v b w n t : Bits) (r : Bank) :
    Executes Dim (DimInput y v b w n t r)
      ([]::y::[]::[]::[]::[]::[]::[]::b::w::n::[]::[]::[]::[]::[]::[]::t::v::[]::[]::[]::[]::[]::r) := by
  let bank0 := DimInput y v b w n t r
  let d := Flow.mass bank0
  have lenv : v.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=DimCode)
  have h0 := saveAt (i:=7) (j:=2) (F:=fun U V => []::y::V::[]::[]::[]::[]::U::b::w::n::[]::[]::[]::[]::[]::[]::t::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[[],y,V,[],[],[],[]],b::w::n::[]::[]::[]::[]::[]::[]::t::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],y],[]::[]::[]::[]::U::b::w::n::[]::[]::[]::[]::[]::[]::t::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (v) ([]) (lenv)
  have h1 := clearAt [[],y,packetWord (v) ([]),[],[],[],[]] (v) (b::w::n::[]::[]::[]::[]::[]::[]::t::[]::[]::[]::[]::[]::[]::r) (lenv)
  have h2 := fetchAt (i:=2) (j:=18) (F:=fun U V => []::y::U::[]::[]::[]::[]::[]::b::w::n::[]::[]::[]::[]::[]::[]::t::V::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[[],y],[]::[]::[]::[]::[]::b::w::n::[]::[]::[]::[]::[]::[]::t::V::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],y,U,[],[],[],[],[],b,w,n,[],[],[],[],[],[],t],[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (v) ([]) (lenv)
  exact h0.next (h1.next (h2))
#print axioms DimOk
end SatReview.Gen.Hist.VM.Tabulator
