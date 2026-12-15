import IntakeCounters
namespace SatReview.Gen.Hist.VM.Intake
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def PlaceCode := spill 0 6 ;; wipe 0 ;; fetch 6 16 ;; spill 1 6 ;; wipe 1 ;; fetch 6 15 ;; spill 17 6 ;; wipe 17 ;; fetch 6 2 ;; wipe 8 ;; put 12 false ;; put 13 false
def Place : Flow.Piece := ⟨PlaceCode.code,Forge.price PlaceCode⟩
def PlaceInput (k y w t b : Bits) (r : Bank) :=
  k::y::[]::[]::w::[]::[]::[]::t::[]::[]::[]::[]::[]::[]::[]::[]::b::r
theorem PlaceOk (k y w t b : Bits) (r : Bank) :
    Executes Place (PlaceInput k y w t b r)
      ([]::[]::b::[]::w::[]::[]::[]::[]::[]::[]::[]::(false::[])::(false::[])::[]::y::k::[]::r) := by
  let bank0 := PlaceInput k y w t b r
  let d := Flow.mass bank0
  have lenk : k.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leny : y.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenb : b.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lent : t.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=PlaceCode)
  have h0 := saveAt (i:=0) (j:=6) (F:=fun U V => U::y::[]::[]::w::[]::V::[]::t::[]::[]::[]::[]::[]::[]::[]::[]::b::r)
    ⟨fun V => ⟨[],y::[]::[]::w::[]::V::[]::t::[]::[]::[]::[]::[]::[]::[]::[]::b::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,y,[],[],w,[]],[]::t::[]::[]::[]::[]::[]::[]::[]::[]::b::r,rfl,fun _ => rfl⟩⟩ (k) ([]) (lenk)
  have h1 := clearAt [] (k) (y::[]::[]::w::[]::packetWord (k) ([])::[]::t::[]::[]::[]::[]::[]::[]::[]::[]::b::r) (lenk)
  have h2 := fetchAt (i:=6) (j:=16) (F:=fun U V => []::y::[]::[]::w::[]::U::[]::t::[]::[]::[]::[]::[]::[]::[]::V::b::r)
    ⟨fun V => ⟨[[],y,[],[],w,[]],[]::t::[]::[]::[]::[]::[]::[]::[]::V::b::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],y,[],[],w,[],U,[],t,[],[],[],[],[],[],[]],b::r,rfl,fun _ => rfl⟩⟩ (k) ([]) (lenk)
  have h3 := saveAt (i:=1) (j:=6) (F:=fun U V => []::U::[]::[]::w::[]::V::[]::t::[]::[]::[]::[]::[]::[]::[]::k::b::r)
    ⟨fun V => ⟨[[]],[]::[]::w::[]::V::[]::t::[]::[]::[]::[]::[]::[]::[]::k::b::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],U,[],[],w,[]],[]::t::[]::[]::[]::[]::[]::[]::[]::k::b::r,rfl,fun _ => rfl⟩⟩ (y) ([]) (leny)
  have h4 := clearAt [[]] (y) ([]::[]::w::[]::packetWord (y) ([])::[]::t::[]::[]::[]::[]::[]::[]::[]::k::b::r) (leny)
  have h5 := fetchAt (i:=6) (j:=15) (F:=fun U V => []::[]::[]::[]::w::[]::U::[]::t::[]::[]::[]::[]::[]::[]::V::k::b::r)
    ⟨fun V => ⟨[[],[],[],[],w,[]],[]::t::[]::[]::[]::[]::[]::[]::V::k::b::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[],[],w,[],U,[],t,[],[],[],[],[],[]],k::b::r,rfl,fun _ => rfl⟩⟩ (y) ([]) (leny)
  have h6 := saveAt (i:=17) (j:=6) (F:=fun U V => []::[]::[]::[]::w::[]::V::[]::t::[]::[]::[]::[]::[]::[]::y::k::U::r)
    ⟨fun V => ⟨[[],[],[],[],w,[],V,[],t,[],[],[],[],[],[],y,k],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[],[],w,[]],[]::t::[]::[]::[]::[]::[]::[]::y::k::U::r,rfl,fun _ => rfl⟩⟩ (b) ([]) (lenb)
  have h7 := clearAt [[],[],[],[],w,[],packetWord (b) ([]),[],t,[],[],[],[],[],[],y,k] (b) (r) (lenb)
  have h8 := fetchAt (i:=6) (j:=2) (F:=fun U V => []::[]::V::[]::w::[]::U::[]::t::[]::[]::[]::[]::[]::[]::y::k::[]::r)
    ⟨fun V => ⟨[[],[],V,[],w,[]],[]::t::[]::[]::[]::[]::[]::[]::y::k::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::w::[]::U::[]::t::[]::[]::[]::[]::[]::[]::y::k::[]::r,rfl,fun _ => rfl⟩⟩ (b) ([]) (lenb)
  have h9 := clearAt [[],[],b,[],w,[],[],[]] (t) ([]::[]::[]::[]::[]::[]::y::k::[]::r) (lent)
  have h10 := write d [[],[],b,[],w,[],[],[],[],[],[],[]] ([]) ([]::[]::y::k::[]::r) false
  have h11 := write d [[],[],b,[],w,[],[],[],[],[],[],[],(false::[])] ([]) ([]::y::k::[]::r) false
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10.next (h11)))))))))))
#print axioms PlaceOk
end SatReview.Gen.Hist.VM.Intake
