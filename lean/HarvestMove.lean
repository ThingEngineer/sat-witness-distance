import HarvestExpand
namespace SatReview.Gen.Hist.VM.Harvest
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def MoveCode := spill 2 3 ;; wipe 2 ;; fetch 3 0 ;; spill 1 2 ;; wipe 1 ;; fetch 2 16 ;; spill 7 2 ;; wipe 7 ;; fetch 2 14 ;; spill 10 2 ;; wipe 10 ;; fetch 2 4 ;; wipe 8 ;; wipe 9
def Move : Flow.Piece := ⟨MoveCode.code,Forge.price MoveCode⟩
def MoveInput (y t p s w n : Bits) (r : Bank) :=
  []::y::t::[]::[]::[]::[]::p::s::w::n::[]::[]::[]::[]::[]::[]::r
theorem MoveOk (y t p s w n : Bits) (r : Bank) :
    Executes Move (MoveInput y t p s w n r)
      (t::[]::[]::[]::n::[]::[]::[]::[]::[]::[]::[]::[]::[]::p::[]::y::r) := by
  let bank0 := MoveInput y t p s w n r
  let d := Flow.mass bank0
  have lent : t.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leny : y.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenp : p.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenn : n.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lens : s.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenw : w.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=MoveCode)
  have h0 := saveAt (i:=2) (j:=3) (F:=fun U V => []::y::U::V::[]::[]::[]::p::s::w::n::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[[],y],V::[]::[]::[]::p::s::w::n::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],y,U],[]::[]::[]::p::s::w::n::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (t) ([]) (lent)
  have h1 := clearAt [[],y] (t) (packetWord (t) ([])::[]::[]::[]::p::s::w::n::[]::[]::[]::[]::[]::[]::r) (lent)
  have h2 := fetchAt (i:=3) (j:=0) (F:=fun U V => V::y::[]::U::[]::[]::[]::p::s::w::n::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[V,y,[]],[]::[]::[]::p::s::w::n::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[],y::[]::U::[]::[]::[]::p::s::w::n::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (t) ([]) (lent)
  have h3 := saveAt (i:=1) (j:=2) (F:=fun U V => t::U::V::[]::[]::[]::[]::p::s::w::n::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[t],V::[]::[]::[]::[]::p::s::w::n::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[t,U],[]::[]::[]::[]::p::s::w::n::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (y) ([]) (leny)
  have h4 := clearAt [t] (y) (packetWord (y) ([])::[]::[]::[]::[]::p::s::w::n::[]::[]::[]::[]::[]::[]::r) (leny)
  have h5 := fetchAt (i:=2) (j:=16) (F:=fun U V => t::[]::U::[]::[]::[]::[]::p::s::w::n::[]::[]::[]::[]::[]::V::r)
    ⟨fun V => ⟨[t,[]],[]::[]::[]::[]::p::s::w::n::[]::[]::[]::[]::[]::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[t,[],U,[],[],[],[],p,s,w,n,[],[],[],[],[]],r,rfl,fun _ => rfl⟩⟩ (y) ([]) (leny)
  have h6 := saveAt (i:=7) (j:=2) (F:=fun U V => t::[]::V::[]::[]::[]::[]::U::s::w::n::[]::[]::[]::[]::[]::y::r)
    ⟨fun V => ⟨[t,[],V,[],[],[],[]],s::w::n::[]::[]::[]::[]::[]::y::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[t,[]],[]::[]::[]::[]::U::s::w::n::[]::[]::[]::[]::[]::y::r,rfl,fun _ => rfl⟩⟩ (p) ([]) (lenp)
  have h7 := clearAt [t,[],packetWord (p) ([]),[],[],[],[]] (p) (s::w::n::[]::[]::[]::[]::[]::y::r) (lenp)
  have h8 := fetchAt (i:=2) (j:=14) (F:=fun U V => t::[]::U::[]::[]::[]::[]::[]::s::w::n::[]::[]::[]::V::[]::y::r)
    ⟨fun V => ⟨[t,[]],[]::[]::[]::[]::[]::s::w::n::[]::[]::[]::V::[]::y::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[t,[],U,[],[],[],[],[],s,w,n,[],[],[]],[]::y::r,rfl,fun _ => rfl⟩⟩ (p) ([]) (lenp)
  have h9 := saveAt (i:=10) (j:=2) (F:=fun U V => t::[]::V::[]::[]::[]::[]::[]::s::w::U::[]::[]::[]::p::[]::y::r)
    ⟨fun V => ⟨[t,[],V,[],[],[],[],[],s,w],[]::[]::[]::p::[]::y::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[t,[]],[]::[]::[]::[]::[]::s::w::U::[]::[]::[]::p::[]::y::r,rfl,fun _ => rfl⟩⟩ (n) ([]) (lenn)
  have h10 := clearAt [t,[],packetWord (n) ([]),[],[],[],[],[],s,w] (n) ([]::[]::[]::p::[]::y::r) (lenn)
  have h11 := fetchAt (i:=2) (j:=4) (F:=fun U V => t::[]::U::[]::V::[]::[]::[]::s::w::[]::[]::[]::[]::p::[]::y::r)
    ⟨fun V => ⟨[t,[]],[]::V::[]::[]::[]::s::w::[]::[]::[]::[]::p::[]::y::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[t,[],U,[]],[]::[]::[]::s::w::[]::[]::[]::[]::p::[]::y::r,rfl,fun _ => rfl⟩⟩ (n) ([]) (lenn)
  have h12 := clearAt [t,[],[],[],n,[],[],[]] (s) (w::[]::[]::[]::[]::p::[]::y::r) (lens)
  have h13 := clearAt [t,[],[],[],n,[],[],[],[]] (w) ([]::[]::[]::[]::p::[]::y::r) (lenw)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10.next (h11.next (h12.next (h13)))))))))))))
#print axioms MoveOk
end SatReview.Gen.Hist.VM.Harvest
