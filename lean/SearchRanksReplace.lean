import SearchRanksLoad
namespace SatReview.Gen.Hist.VM.SearchRanks
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def ReplaceCode := wipe 19 ;; spill 6 2 ;; wipe 6 ;; fetch 2 19
def Replace : Flow.Piece := ⟨ReplaceCode.code,Forge.price ReplaceCode⟩
def ReplaceInput (z p n y x t u : Bits) (r : Bank) :=
  []::[]::[]::[]::[]::[]::z::[]::[]::[]::[]::[]::[]::[]::p::n::y::x::t::u::r
theorem ReplaceOk (z p n y x t u : Bits) (r : Bank) :
    Executes Replace (ReplaceInput z p n y x t u r)
      ([]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::p::n::y::x::t::z::r) := by
  let bank0 := ReplaceInput z p n y x t u r
  let d := Flow.mass bank0
  have lenu : u.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenz : z.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=ReplaceCode)
  have h0 := clearAt [[],[],[],[],[],[],z,[],[],[],[],[],[],[],p,n,y,x,t] (u) (r) (lenu)
  have h1 := saveAt (i:=6) (j:=2) (F:=fun U V => []::[]::V::[]::[]::[]::U::[]::[]::[]::[]::[]::[]::[]::p::n::y::x::t::[]::r)
    ⟨fun V => ⟨[[],[],V,[],[],[]],[]::[]::[]::[]::[]::[]::[]::p::n::y::x::t::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::[]::U::[]::[]::[]::[]::[]::[]::[]::p::n::y::x::t::[]::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  have h2 := clearAt [[],[],packetWord (z) ([]),[],[],[]] (z) ([]::[]::[]::[]::[]::[]::[]::p::n::y::x::t::[]::r) (lenz)
  have h3 := fetchAt (i:=2) (j:=19) (F:=fun U V => []::[]::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::p::n::y::x::t::V::r)
    ⟨fun V => ⟨[[],[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::p::n::y::x::t::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],[],[],[],[],[],[],[],[],[],[],p,n,y,x,t],r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  exact h0.next (h1.next (h2.next (h3)))
#print axioms ReplaceOk
end SatReview.Gen.Hist.VM.SearchRanks
