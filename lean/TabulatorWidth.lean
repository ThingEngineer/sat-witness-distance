import TabulatorDim
namespace SatReview.Gen.Hist.VM.Tabulator
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def WidthCode := spill 7 2 ;; wipe 7 ;; fetch 2 19
def Width : Flow.Piece := ⟨WidthCode.code,Forge.price WidthCode⟩
def WidthInput (y v b w n t u : Bits) (r : Bank) :=
  []::y::[]::[]::[]::[]::[]::v::b::w::n::[]::[]::[]::[]::[]::[]::t::u::[]::[]::[]::[]::[]::r
theorem WidthOk (y v b w n t u : Bits) (r : Bank) :
    Executes Width (WidthInput y v b w n t u r)
      ([]::y::[]::[]::[]::[]::[]::[]::b::w::n::[]::[]::[]::[]::[]::[]::t::u::v::[]::[]::[]::[]::r) := by
  let bank0 := WidthInput y v b w n t u r
  let d := Flow.mass bank0
  have lenv : v.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=WidthCode)
  have h0 := saveAt (i:=7) (j:=2) (F:=fun U V => []::y::V::[]::[]::[]::[]::U::b::w::n::[]::[]::[]::[]::[]::[]::t::u::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[[],y,V,[],[],[],[]],b::w::n::[]::[]::[]::[]::[]::[]::t::u::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],y],[]::[]::[]::[]::U::b::w::n::[]::[]::[]::[]::[]::[]::t::u::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (v) ([]) (lenv)
  have h1 := clearAt [[],y,packetWord (v) ([]),[],[],[],[]] (v) (b::w::n::[]::[]::[]::[]::[]::[]::t::u::[]::[]::[]::[]::[]::r) (lenv)
  have h2 := fetchAt (i:=2) (j:=19) (F:=fun U V => []::y::U::[]::[]::[]::[]::[]::b::w::n::[]::[]::[]::[]::[]::[]::t::u::V::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[[],y],[]::[]::[]::[]::[]::b::w::n::[]::[]::[]::[]::[]::[]::t::u::V::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],y,U,[],[],[],[],[],b,w,n,[],[],[],[],[],[],t,u],[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (v) ([]) (lenv)
  exact h0.next (h1.next (h2))
#print axioms WidthOk
end SatReview.Gen.Hist.VM.Tabulator
