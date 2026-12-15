import CandidateExact
namespace SatReview.Gen.Hist.VM.SearchRanks
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def LoadCode := Start.twin 17 1 ;; Start.twin 18 8
def Load : Flow.Piece := ⟨LoadCode.code,Forge.price LoadCode⟩
def LoadInput (p n y x t u : Bits) (r : Bank) :=
  []::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::p::n::y::x::t::u::r
theorem LoadOk (p n y x t u : Bits) (r : Bank) :
    Executes Load (LoadInput p n y x t u r)
      ([]::x::[]::[]::[]::[]::[]::[]::t::[]::[]::[]::[]::[]::p::n::y::x::t::u::r) := by
  let bank0 := LoadInput p n y x t u r
  let d := Flow.mass bank0
  have lenx : x.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lent : t.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=LoadCode)
  have h0 := twinOk (i:=16) (j:=0) (F:=fun U V => V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::p::n::y::U::t::u::r)
    ⟨fun V => ⟨[V,[],[],[],[],[],[],[],[],[],[],[],[],p,n,y],t::u::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::p::n::y::U::t::u::r,rfl,fun _ => rfl⟩⟩
    (x) ([]) (lenx)
  have h1 := twinOk (i:=17) (j:=7) (F:=fun U V => x::[]::[]::[]::[]::[]::[]::V::[]::[]::[]::[]::[]::p::n::y::x::U::u::r)
    ⟨fun V => ⟨[x,[],[],[],[],[],[],V,[],[],[],[],[],p,n,y,x],u::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[x,[],[],[],[],[],[]],[]::[]::[]::[]::[]::p::n::y::x::U::u::r,rfl,fun _ => rfl⟩⟩
    (t) ([]) (lent)
  exact h0.next (h1)
#print axioms LoadOk
end SatReview.Gen.Hist.VM.SearchRanks
