import DimensionsSlot6
namespace SatReview.Gen.Hist.VM.Dimensions
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Slot5Code := spill 7 5 ;; wipe 7 ;; fetch 5 16
def Slot5 : Flow.Piece := ⟨Slot5Code.code,Forge.price Slot5Code⟩
def Slot5Input (x y t j a s w n : Bits) (r : Bank) :=
  x::y::t::j::[]::[]::[]::a::s::w::n::[]::[]::[]::[]::[]::[]::r
theorem Slot5Ok (x y t j a s w n : Bits) (r : Bank) :
    Executes Slot5 (Slot5Input x y t j a s w n r)
      (x::y::t::j::[]::[]::[]::[]::s::w::n::[]::[]::[]::[]::[]::a::r) := by
  let bank0 := Slot5Input x y t j a s w n r
  let d := Flow.mass bank0
  have lena : a.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=Slot5Code)
  have h0 := saveAt (i:=7) (j:=5) (F:=fun U V => x::y::t::j::[]::V::[]::U::s::w::n::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[x,y,t,j,[],V,[]],s::w::n::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[x,y,t,j,[]],[]::U::s::w::n::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (a) ([]) (lena)
  have h1 := clearAt [x,y,t,j,[],packetWord (a) ([]),[]] (a) (s::w::n::[]::[]::[]::[]::[]::[]::r) (lena)
  have h2 := fetchAt (i:=5) (j:=16) (F:=fun U V => x::y::t::j::[]::U::[]::[]::s::w::n::[]::[]::[]::[]::[]::V::r)
    ⟨fun V => ⟨[x,y,t,j,[]],[]::[]::s::w::n::[]::[]::[]::[]::[]::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[x,y,t,j,[],U,[],[],s,w,n,[],[],[],[],[]],r,rfl,fun _ => rfl⟩⟩ (a) ([]) (lena)
  exact h0.next (h1.next (h2))
#print axioms Slot5Ok
end SatReview.Gen.Hist.VM.Dimensions
