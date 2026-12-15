import DuplexAxis
namespace SatReview.Gen.Hist.VM.Duplex
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def StoreCode := spill 18 2 ;; wipe 18 ;; fetch 2 19
def Store : Flow.Piece := ⟨StoreCode.code,Forge.price StoreCode⟩
def StoreInput (g i x k c t n y u o : Bits) (r : Bank) :=
  g::i::[]::[]::x::[]::[]::k::c::t::n::y::u::[]::[]::[]::[]::[]::o::[]::r
theorem StoreOk (g i x k c t n y u o : Bits) (r : Bank) :
    Executes Store (StoreInput g i x k c t n y u o r)
      (g::i::[]::[]::x::[]::[]::k::c::t::n::y::u::[]::[]::[]::[]::[]::[]::o::r) := by
  let bank0 := StoreInput g i x k c t n y u o r
  let d := Flow.mass bank0
  have leno : o.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=StoreCode)
  have h0 := saveAt (i:=18) (j:=2) (F:=fun U V => g::i::V::[]::x::[]::[]::k::c::t::n::y::u::[]::[]::[]::[]::[]::U::[]::r)
    ⟨fun V => ⟨[g,i,V,[],x,[],[],k,c,t,n,y,u,[],[],[],[],[]],[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::x::[]::[]::k::c::t::n::y::u::[]::[]::[]::[]::[]::U::[]::r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  have h1 := clearAt [g,i,packetWord (o) ([]),[],x,[],[],k,c,t,n,y,u,[],[],[],[],[]] (o) ([]::r) (leno)
  have h2 := fetchAt (i:=2) (j:=19) (F:=fun U V => g::i::U::[]::x::[]::[]::k::c::t::n::y::u::[]::[]::[]::[]::[]::[]::V::r)
    ⟨fun V => ⟨[g,i],[]::x::[]::[]::k::c::t::n::y::u::[]::[]::[]::[]::[]::[]::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],x,[],[],k,c,t,n,y,u,[],[],[],[],[],[]],r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  exact h0.next (h1.next (h2))
#print axioms StoreOk
end SatReview.Gen.Hist.VM.Duplex
