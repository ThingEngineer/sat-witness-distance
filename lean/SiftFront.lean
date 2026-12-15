import SiftSave
namespace SatReview.Gen.Hist.VM.Sift
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def FrontCode := wipe 0 ;; wipe 5 ;; wipe 10 ;; wipe 11 ;; wipe 18 ;; wipe 19 ;; spill 20 2 ;; wipe 20 ;; fetch 2 1 ;; spill 22 2 ;; wipe 22 ;; fetch 2 0 ;; spill 23 2 ;; wipe 23 ;; fetch 2 5
def Front : Flow.Piece := ⟨FrontCode.code,Forge.price FrontCode⟩
def FrontInput (y m w n g o v k t : Bits) (r : Bank) :=
  y::[]::[]::[]::[]::m::[]::[]::[]::[]::w::n::[]::[]::[]::[]::[]::[]::g::o::v::[]::k::t::r
theorem FrontOk (y m w n g o v k t : Bits) (r : Bank) :
    Executes Front (FrontInput y m w n g o v k t r)
      (k::v::[]::[]::[]::t::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r) := by
  let bank0 := FrontInput y m w n g o v k t r
  let d := Flow.mass bank0
  have leny : y.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenm : m.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenw : w.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenn : n.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leng : g.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leno : o.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenv : v.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenk : k.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lent : t.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=FrontCode)
  have h0 := clearAt [] (y) ([]::[]::[]::[]::m::[]::[]::[]::[]::w::n::[]::[]::[]::[]::[]::[]::g::o::v::[]::k::t::r) (leny)
  have h1 := clearAt [[],[],[],[],[]] (m) ([]::[]::[]::[]::w::n::[]::[]::[]::[]::[]::[]::g::o::v::[]::k::t::r) (lenm)
  have h2 := clearAt [[],[],[],[],[],[],[],[],[],[]] (w) (n::[]::[]::[]::[]::[]::[]::g::o::v::[]::k::t::r) (lenw)
  have h3 := clearAt [[],[],[],[],[],[],[],[],[],[],[]] (n) ([]::[]::[]::[]::[]::[]::g::o::v::[]::k::t::r) (lenn)
  have h4 := clearAt [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] (g) (o::v::[]::k::t::r) (leng)
  have h5 := clearAt [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] (o) (v::[]::k::t::r) (leno)
  have h6 := saveAt (i:=20) (j:=2) (F:=fun U V => []::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::[]::k::t::r)
    ⟨fun V => ⟨[[],[],V,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],[]::k::t::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::[]::k::t::r,rfl,fun _ => rfl⟩⟩ (v) ([]) (lenv)
  have h7 := clearAt [[],[],packetWord (v) ([]),[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] (v) ([]::k::t::r) (lenv)
  have h8 := fetchAt (i:=2) (j:=1) (F:=fun U V => []::V::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::k::t::r)
    ⟨fun V => ⟨[[],V],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::k::t::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[]],U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::k::t::r,rfl,fun _ => rfl⟩⟩ (v) ([]) (lenv)
  have h9 := saveAt (i:=22) (j:=2) (F:=fun U V => []::v::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::t::r)
    ⟨fun V => ⟨[[],v,V,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],t::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],v],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::t::r,rfl,fun _ => rfl⟩⟩ (k) ([]) (lenk)
  have h10 := clearAt [[],v,packetWord (k) ([]),[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] (k) (t::r) (lenk)
  have h11 := fetchAt (i:=2) (j:=0) (F:=fun U V => V::v::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::t::r)
    ⟨fun V => ⟨[V,v],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::t::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[],v::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::t::r,rfl,fun _ => rfl⟩⟩ (k) ([]) (lenk)
  have h12 := saveAt (i:=23) (j:=2) (F:=fun U V => k::v::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::r)
    ⟨fun V => ⟨[k,v,V,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[k,v],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::r,rfl,fun _ => rfl⟩⟩ (t) ([]) (lent)
  have h13 := clearAt [k,v,packetWord (t) ([]),[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] (t) (r) (lent)
  have h14 := fetchAt (i:=2) (j:=5) (F:=fun U V => k::v::U::[]::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[k,v],[]::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[k,v,U,[],[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (t) ([]) (lent)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10.next (h11.next (h12.next (h13.next (h14))))))))))))))
#print axioms FrontOk
end SatReview.Gen.Hist.VM.Sift
