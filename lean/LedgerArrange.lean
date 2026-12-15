import LedgerPredict
namespace SatReview.Gen.Hist.VM.Ledger
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def ArrangeCode := spill 9 2 ;; wipe 9 ;; fetch 2 4 ;; spill 11 2 ;; wipe 11 ;; fetch 2 5 ;; spill 10 2 ;; wipe 10 ;; fetch 2 9 ;; spill 12 2 ;; wipe 12 ;; fetch 2 10 ;; spill 13 2 ;; wipe 13 ;; fetch 2 11 ;; spill 6 2 ;; wipe 6 ;; fetch 2 12 ;; spill 9 2 ;; wipe 9 ;; fetch 2 13
def Arrange : Flow.Piece := ⟨ArrangeCode.code,Forge.price ArrangeCode⟩
def ArrangeInput (t p v m w k : Bits) (r : Bank) :=
  []::[]::[]::[]::[]::[]::t::[]::[]::p::v::m::w::k::r
theorem ArrangeOk (t p v m w k : Bits) (r : Bank) :
    Executes Arrange (ArrangeInput t p v m w k r)
      ([]::[]::[]::[]::p::m::[]::[]::[]::[]::w::k::t::v::r) := by
  let bank0 := ArrangeInput t p v m w k r
  let d := Flow.mass bank0
  have lenp : p.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenm : m.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenv : v.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenw : w.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenk : k.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lent : t.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=ArrangeCode)
  have h0 := saveAt (i:=9) (j:=2) (F:=fun U V => []::[]::V::[]::[]::[]::t::[]::[]::U::v::m::w::k::r)
    ⟨fun V => ⟨[[],[],V,[],[],[],t,[],[]],v::m::w::k::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::[]::t::[]::[]::U::v::m::w::k::r,rfl,fun _ => rfl⟩⟩ (p) ([]) (lenp)
  have h1 := clearAt [[],[],packetWord (p) ([]),[],[],[],t,[],[]] (p) (v::m::w::k::r) (lenp)
  have h2 := fetchAt (i:=2) (j:=4) (F:=fun U V => []::[]::U::[]::V::[]::t::[]::[]::[]::v::m::w::k::r)
    ⟨fun V => ⟨[[],[]],[]::V::[]::t::[]::[]::[]::v::m::w::k::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[]],[]::t::[]::[]::[]::v::m::w::k::r,rfl,fun _ => rfl⟩⟩ (p) ([]) (lenp)
  have h3 := saveAt (i:=11) (j:=2) (F:=fun U V => []::[]::V::[]::p::[]::t::[]::[]::[]::v::U::w::k::r)
    ⟨fun V => ⟨[[],[],V,[],p,[],t,[],[],[],v],w::k::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::p::[]::t::[]::[]::[]::v::U::w::k::r,rfl,fun _ => rfl⟩⟩ (m) ([]) (lenm)
  have h4 := clearAt [[],[],packetWord (m) ([]),[],p,[],t,[],[],[],v] (m) (w::k::r) (lenm)
  have h5 := fetchAt (i:=2) (j:=5) (F:=fun U V => []::[]::U::[]::p::V::t::[]::[]::[]::v::[]::w::k::r)
    ⟨fun V => ⟨[[],[]],[]::p::V::t::[]::[]::[]::v::[]::w::k::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],p],t::[]::[]::[]::v::[]::w::k::r,rfl,fun _ => rfl⟩⟩ (m) ([]) (lenm)
  have h6 := saveAt (i:=10) (j:=2) (F:=fun U V => []::[]::V::[]::p::m::t::[]::[]::[]::U::[]::w::k::r)
    ⟨fun V => ⟨[[],[],V,[],p,m,t,[],[],[]],[]::w::k::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::p::m::t::[]::[]::[]::U::[]::w::k::r,rfl,fun _ => rfl⟩⟩ (v) ([]) (lenv)
  have h7 := clearAt [[],[],packetWord (v) ([]),[],p,m,t,[],[],[]] (v) ([]::w::k::r) (lenv)
  have h8 := fetchAt (i:=2) (j:=9) (F:=fun U V => []::[]::U::[]::p::m::t::[]::[]::V::[]::[]::w::k::r)
    ⟨fun V => ⟨[[],[]],[]::p::m::t::[]::[]::V::[]::[]::w::k::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],p,m,t,[],[]],[]::[]::w::k::r,rfl,fun _ => rfl⟩⟩ (v) ([]) (lenv)
  have h9 := saveAt (i:=12) (j:=2) (F:=fun U V => []::[]::V::[]::p::m::t::[]::[]::v::[]::[]::U::k::r)
    ⟨fun V => ⟨[[],[],V,[],p,m,t,[],[],v,[],[]],k::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::p::m::t::[]::[]::v::[]::[]::U::k::r,rfl,fun _ => rfl⟩⟩ (w) ([]) (lenw)
  have h10 := clearAt [[],[],packetWord (w) ([]),[],p,m,t,[],[],v,[],[]] (w) (k::r) (lenw)
  have h11 := fetchAt (i:=2) (j:=10) (F:=fun U V => []::[]::U::[]::p::m::t::[]::[]::v::V::[]::[]::k::r)
    ⟨fun V => ⟨[[],[]],[]::p::m::t::[]::[]::v::V::[]::[]::k::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],p,m,t,[],[],v],[]::[]::k::r,rfl,fun _ => rfl⟩⟩ (w) ([]) (lenw)
  have h12 := saveAt (i:=13) (j:=2) (F:=fun U V => []::[]::V::[]::p::m::t::[]::[]::v::w::[]::[]::U::r)
    ⟨fun V => ⟨[[],[],V,[],p,m,t,[],[],v,w,[],[]],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::p::m::t::[]::[]::v::w::[]::[]::U::r,rfl,fun _ => rfl⟩⟩ (k) ([]) (lenk)
  have h13 := clearAt [[],[],packetWord (k) ([]),[],p,m,t,[],[],v,w,[],[]] (k) (r) (lenk)
  have h14 := fetchAt (i:=2) (j:=11) (F:=fun U V => []::[]::U::[]::p::m::t::[]::[]::v::w::V::[]::[]::r)
    ⟨fun V => ⟨[[],[]],[]::p::m::t::[]::[]::v::w::V::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],p,m,t,[],[],v,w],[]::[]::r,rfl,fun _ => rfl⟩⟩ (k) ([]) (lenk)
  have h15 := saveAt (i:=6) (j:=2) (F:=fun U V => []::[]::V::[]::p::m::U::[]::[]::v::w::k::[]::[]::r)
    ⟨fun V => ⟨[[],[],V,[],p,m],[]::[]::v::w::k::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::p::m::U::[]::[]::v::w::k::[]::[]::r,rfl,fun _ => rfl⟩⟩ (t) ([]) (lent)
  have h16 := clearAt [[],[],packetWord (t) ([]),[],p,m] (t) ([]::[]::v::w::k::[]::[]::r) (lent)
  have h17 := fetchAt (i:=2) (j:=12) (F:=fun U V => []::[]::U::[]::p::m::[]::[]::[]::v::w::k::V::[]::r)
    ⟨fun V => ⟨[[],[]],[]::p::m::[]::[]::[]::v::w::k::V::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],p,m,[],[],[],v,w,k],[]::r,rfl,fun _ => rfl⟩⟩ (t) ([]) (lent)
  have h18 := saveAt (i:=9) (j:=2) (F:=fun U V => []::[]::V::[]::p::m::[]::[]::[]::U::w::k::t::[]::r)
    ⟨fun V => ⟨[[],[],V,[],p,m,[],[],[]],w::k::t::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::p::m::[]::[]::[]::U::w::k::t::[]::r,rfl,fun _ => rfl⟩⟩ (v) ([]) (lenv)
  have h19 := clearAt [[],[],packetWord (v) ([]),[],p,m,[],[],[]] (v) (w::k::t::[]::r) (lenv)
  have h20 := fetchAt (i:=2) (j:=13) (F:=fun U V => []::[]::U::[]::p::m::[]::[]::[]::[]::w::k::t::V::r)
    ⟨fun V => ⟨[[],[]],[]::p::m::[]::[]::[]::[]::w::k::t::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],p,m,[],[],[],[],w,k,t],r,rfl,fun _ => rfl⟩⟩ (v) ([]) (lenv)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10.next (h11.next (h12.next (h13.next (h14.next (h15.next (h16.next (h17.next (h18.next (h19.next (h20))))))))))))))))))))
#print axioms ArrangeOk
end SatReview.Gen.Hist.VM.Ledger
