import KnowledgeRepeated
namespace SatReview.Gen.Hist.VM.Knowledge
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def TransferCode := wipe 8 ;; spill 13 2 ;; wipe 13 ;; fetch 2 7 ;; spill 12 2 ;; wipe 12 ;; fetch 2 10 ;; spill 14 2 ;; wipe 14 ;; fetch 2 11 ;; spill 15 2 ;; wipe 15 ;; fetch 2 12 ;; spill 16 2 ;; wipe 16 ;; fetch 2 13
def Transfer : Flow.Piece := ⟨TransferCode.code,Forge.price TransferCode⟩
def TransferInput (t b f o m w k : Bits) (r : Bank) :=
  []::[]::[]::[]::[]::[]::t::[]::b::[]::[]::[]::f::o::m::w::k::r
theorem TransferOk (t b f o m w k : Bits) (r : Bank) :
    Executes Transfer (TransferInput t b f o m w k r)
      ([]::[]::[]::[]::[]::[]::t::o::[]::[]::f::m::w::k::[]::[]::[]::r) := by
  let bank0 := TransferInput t b f o m w k r
  let d := Flow.mass bank0
  have lenb : b.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leno : o.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenf : f.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenm : m.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenw : w.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenk : k.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=TransferCode)
  have h0 := clearAt [[],[],[],[],[],[],t,[]] (b) ([]::[]::[]::f::o::m::w::k::r) (lenb)
  have h1 := saveAt (i:=13) (j:=2) (F:=fun U V => []::[]::V::[]::[]::[]::t::[]::[]::[]::[]::[]::f::U::m::w::k::r)
    ⟨fun V => ⟨[[],[],V,[],[],[],t,[],[],[],[],[],f],m::w::k::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::[]::t::[]::[]::[]::[]::[]::f::U::m::w::k::r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  have h2 := clearAt [[],[],packetWord (o) ([]),[],[],[],t,[],[],[],[],[],f] (o) (m::w::k::r) (leno)
  have h3 := fetchAt (i:=2) (j:=7) (F:=fun U V => []::[]::U::[]::[]::[]::t::V::[]::[]::[]::[]::f::[]::m::w::k::r)
    ⟨fun V => ⟨[[],[]],[]::[]::[]::t::V::[]::[]::[]::[]::f::[]::m::w::k::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],[],[],t],[]::[]::[]::[]::f::[]::m::w::k::r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  have h4 := saveAt (i:=12) (j:=2) (F:=fun U V => []::[]::V::[]::[]::[]::t::o::[]::[]::[]::[]::U::[]::m::w::k::r)
    ⟨fun V => ⟨[[],[],V,[],[],[],t,o,[],[],[],[]],[]::m::w::k::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::[]::t::o::[]::[]::[]::[]::U::[]::m::w::k::r,rfl,fun _ => rfl⟩⟩ (f) ([]) (lenf)
  have h5 := clearAt [[],[],packetWord (f) ([]),[],[],[],t,o,[],[],[],[]] (f) ([]::m::w::k::r) (lenf)
  have h6 := fetchAt (i:=2) (j:=10) (F:=fun U V => []::[]::U::[]::[]::[]::t::o::[]::[]::V::[]::[]::[]::m::w::k::r)
    ⟨fun V => ⟨[[],[]],[]::[]::[]::t::o::[]::[]::V::[]::[]::[]::m::w::k::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],[],[],t,o,[],[]],[]::[]::[]::m::w::k::r,rfl,fun _ => rfl⟩⟩ (f) ([]) (lenf)
  have h7 := saveAt (i:=14) (j:=2) (F:=fun U V => []::[]::V::[]::[]::[]::t::o::[]::[]::f::[]::[]::[]::U::w::k::r)
    ⟨fun V => ⟨[[],[],V,[],[],[],t,o,[],[],f,[],[],[]],w::k::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::[]::t::o::[]::[]::f::[]::[]::[]::U::w::k::r,rfl,fun _ => rfl⟩⟩ (m) ([]) (lenm)
  have h8 := clearAt [[],[],packetWord (m) ([]),[],[],[],t,o,[],[],f,[],[],[]] (m) (w::k::r) (lenm)
  have h9 := fetchAt (i:=2) (j:=11) (F:=fun U V => []::[]::U::[]::[]::[]::t::o::[]::[]::f::V::[]::[]::[]::w::k::r)
    ⟨fun V => ⟨[[],[]],[]::[]::[]::t::o::[]::[]::f::V::[]::[]::[]::w::k::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],[],[],t,o,[],[],f],[]::[]::[]::w::k::r,rfl,fun _ => rfl⟩⟩ (m) ([]) (lenm)
  have h10 := saveAt (i:=15) (j:=2) (F:=fun U V => []::[]::V::[]::[]::[]::t::o::[]::[]::f::m::[]::[]::[]::U::k::r)
    ⟨fun V => ⟨[[],[],V,[],[],[],t,o,[],[],f,m,[],[],[]],k::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::[]::t::o::[]::[]::f::m::[]::[]::[]::U::k::r,rfl,fun _ => rfl⟩⟩ (w) ([]) (lenw)
  have h11 := clearAt [[],[],packetWord (w) ([]),[],[],[],t,o,[],[],f,m,[],[],[]] (w) (k::r) (lenw)
  have h12 := fetchAt (i:=2) (j:=12) (F:=fun U V => []::[]::U::[]::[]::[]::t::o::[]::[]::f::m::V::[]::[]::[]::k::r)
    ⟨fun V => ⟨[[],[]],[]::[]::[]::t::o::[]::[]::f::m::V::[]::[]::[]::k::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],[],[],t,o,[],[],f,m],[]::[]::[]::k::r,rfl,fun _ => rfl⟩⟩ (w) ([]) (lenw)
  have h13 := saveAt (i:=16) (j:=2) (F:=fun U V => []::[]::V::[]::[]::[]::t::o::[]::[]::f::m::w::[]::[]::[]::U::r)
    ⟨fun V => ⟨[[],[],V,[],[],[],t,o,[],[],f,m,w,[],[],[]],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::[]::t::o::[]::[]::f::m::w::[]::[]::[]::U::r,rfl,fun _ => rfl⟩⟩ (k) ([]) (lenk)
  have h14 := clearAt [[],[],packetWord (k) ([]),[],[],[],t,o,[],[],f,m,w,[],[],[]] (k) (r) (lenk)
  have h15 := fetchAt (i:=2) (j:=13) (F:=fun U V => []::[]::U::[]::[]::[]::t::o::[]::[]::f::m::w::V::[]::[]::[]::r)
    ⟨fun V => ⟨[[],[]],[]::[]::[]::t::o::[]::[]::f::m::w::V::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],[],[],t,o,[],[],f,m,w],[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (k) ([]) (lenk)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10.next (h11.next (h12.next (h13.next (h14.next (h15)))))))))))))))
#print axioms TransferOk
end SatReview.Gen.Hist.VM.Knowledge
