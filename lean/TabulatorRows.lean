import LeastMachine
namespace SatReview.Gen.Hist.VM.Tabulator
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def RowsCode := spill 7 2 ;; wipe 7 ;; fetch 2 17
def Rows : Flow.Piece := ⟨RowsCode.code,Forge.price RowsCode⟩
def RowsInput (y v b w n : Bits) (r : Bank) :=
  []::y::[]::[]::[]::[]::[]::v::b::w::n::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
theorem RowsOk (y v b w n : Bits) (r : Bank) :
    Executes Rows (RowsInput y v b w n r)
      ([]::y::[]::[]::[]::[]::[]::[]::b::w::n::[]::[]::[]::[]::[]::[]::v::[]::[]::[]::[]::[]::[]::r) := by
  let bank0 := RowsInput y v b w n r
  let d := Flow.mass bank0
  have lenv : v.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=RowsCode)
  have h0 := saveAt (i:=7) (j:=2) (F:=fun U V => []::y::V::[]::[]::[]::[]::U::b::w::n::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[[],y,V,[],[],[],[]],b::w::n::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],y],[]::[]::[]::[]::U::b::w::n::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (v) ([]) (lenv)
  have h1 := clearAt [[],y,packetWord (v) ([]),[],[],[],[]] (v) (b::w::n::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r) (lenv)
  have h2 := fetchAt (i:=2) (j:=17) (F:=fun U V => []::y::U::[]::[]::[]::[]::[]::b::w::n::[]::[]::[]::[]::[]::[]::V::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[[],y],[]::[]::[]::[]::[]::b::w::n::[]::[]::[]::[]::[]::[]::V::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],y,U,[],[],[],[],[],b,w,n,[],[],[],[],[],[]],[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (v) ([]) (lenv)
  exact h0.next (h1.next (h2))
#print axioms RowsOk
end SatReview.Gen.Hist.VM.Tabulator
