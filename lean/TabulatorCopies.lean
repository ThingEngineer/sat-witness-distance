import TabulatorWidth
namespace SatReview.Gen.Hist.VM.Tabulator
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def CopiesCode := spill 7 2 ;; wipe 7 ;; fetch 2 22
def Copies : Flow.Piece := ⟨CopiesCode.code,Forge.price CopiesCode⟩
def CopiesInput (y v b w n t u k : Bits) (r : Bank) :=
  []::y::[]::[]::[]::[]::[]::v::b::w::n::[]::[]::[]::[]::[]::[]::t::u::k::[]::[]::[]::[]::r
theorem CopiesOk (y v b w n t u k : Bits) (r : Bank) :
    Executes Copies (CopiesInput y v b w n t u k r)
      ([]::y::[]::[]::[]::[]::[]::[]::b::w::n::[]::[]::[]::[]::[]::[]::t::u::k::[]::[]::v::[]::r) := by
  let bank0 := CopiesInput y v b w n t u k r
  let d := Flow.mass bank0
  have lenv : v.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=CopiesCode)
  have h0 := saveAt (i:=7) (j:=2) (F:=fun U V => []::y::V::[]::[]::[]::[]::U::b::w::n::[]::[]::[]::[]::[]::[]::t::u::k::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[[],y,V,[],[],[],[]],b::w::n::[]::[]::[]::[]::[]::[]::t::u::k::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],y],[]::[]::[]::[]::U::b::w::n::[]::[]::[]::[]::[]::[]::t::u::k::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (v) ([]) (lenv)
  have h1 := clearAt [[],y,packetWord (v) ([]),[],[],[],[]] (v) (b::w::n::[]::[]::[]::[]::[]::[]::t::u::k::[]::[]::[]::[]::r) (lenv)
  have h2 := fetchAt (i:=2) (j:=22) (F:=fun U V => []::y::U::[]::[]::[]::[]::[]::b::w::n::[]::[]::[]::[]::[]::[]::t::u::k::[]::[]::V::[]::r)
    ⟨fun V => ⟨[[],y],[]::[]::[]::[]::[]::b::w::n::[]::[]::[]::[]::[]::[]::t::u::k::[]::[]::V::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],y,U,[],[],[],[],[],b,w,n,[],[],[],[],[],[],t,u,k,[],[]],[]::r,rfl,fun _ => rfl⟩⟩ (v) ([]) (lenv)
  exact h0.next (h1.next (h2))
#print axioms CopiesOk
end SatReview.Gen.Hist.VM.Tabulator
