import DimensionsSlot5
namespace SatReview.Gen.Hist.VM.Dimensions
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Slot4Code := spill 7 5 ;; wipe 7 ;; fetch 5 15
def Slot4 : Flow.Piece := ⟨Slot4Code.code,Forge.price Slot4Code⟩
def Slot4Input (x y t j a s w n : Bits) (r : Bank) :=
  x::y::t::j::[]::[]::[]::a::s::w::n::[]::[]::[]::[]::[]::r
theorem Slot4Ok (x y t j a s w n : Bits) (r : Bank) :
    Executes Slot4 (Slot4Input x y t j a s w n r)
      (x::y::t::j::[]::[]::[]::[]::s::w::n::[]::[]::[]::[]::a::r) := by
  let bank0 := Slot4Input x y t j a s w n r
  let d := Flow.mass bank0
  have lena : a.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=Slot4Code)
  have h0 := saveAt (i:=7) (j:=5) (F:=fun U V => x::y::t::j::[]::V::[]::U::s::w::n::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[x,y,t,j,[],V,[]],s::w::n::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[x,y,t,j,[]],[]::U::s::w::n::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (a) ([]) (lena)
  have h1 := clearAt [x,y,t,j,[],packetWord (a) ([]),[]] (a) (s::w::n::[]::[]::[]::[]::[]::r) (lena)
  have h2 := fetchAt (i:=5) (j:=15) (F:=fun U V => x::y::t::j::[]::U::[]::[]::s::w::n::[]::[]::[]::[]::V::r)
    ⟨fun V => ⟨[x,y,t,j,[]],[]::[]::s::w::n::[]::[]::[]::[]::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[x,y,t,j,[],U,[],[],s,w,n,[],[],[],[]],r,rfl,fun _ => rfl⟩⟩ (a) ([]) (lena)
  exact h0.next (h1.next (h2))
#print axioms Slot4Ok
end SatReview.Gen.Hist.VM.Dimensions
