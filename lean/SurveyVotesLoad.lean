import QuotasExact
namespace SatReview.Gen.Hist.VM.SurveyVotes
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def LoadCode := spill 0 2 ;; wipe 0 ;; fetch 2 17 ;; Start.twin 17 8 ;; Start.twin 18 7 ;; Start.twin 19 13 ;; spill 5 2 ;; wipe 5 ;; fetch 2 14 ;; spill 10 2 ;; wipe 10 ;; fetch 2 15 ;; spill 11 2 ;; wipe 11 ;; fetch 2 16
def Load : Flow.Piece := ⟨LoadCode.code,Forge.price LoadCode⟩
def LoadInput (y m w n g o z : Bits) (r : Bank) :=
  y::[]::[]::[]::[]::m::[]::[]::[]::[]::w::n::[]::[]::[]::[]::[]::[]::g::o::z::r
theorem LoadOk (y m w n g o z : Bits) (r : Bank) :
    Executes Load (LoadInput y m w n g o z r)
      ([]::[]::[]::[]::[]::[]::[]::g::y::[]::[]::[]::[]::o::m::w::n::y::g::o::z::r) := by
  let bank0 := LoadInput y m w n g o z r
  let d := Flow.mass bank0
  have leny : y.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leng : g.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leno : o.length ≤ d := by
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
  apply Flow.charge (p:=LoadCode)
  have h0 := saveAt (i:=0) (j:=2) (F:=fun U V => U::[]::V::[]::[]::m::[]::[]::[]::[]::w::n::[]::[]::[]::[]::[]::[]::g::o::z::r)
    ⟨fun V => ⟨[],[]::V::[]::[]::m::[]::[]::[]::[]::w::n::[]::[]::[]::[]::[]::[]::g::o::z::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,[]],[]::[]::m::[]::[]::[]::[]::w::n::[]::[]::[]::[]::[]::[]::g::o::z::r,rfl,fun _ => rfl⟩⟩ (y) ([]) (leny)
  have h1 := clearAt [] (y) ([]::packetWord (y) ([])::[]::[]::m::[]::[]::[]::[]::w::n::[]::[]::[]::[]::[]::[]::g::o::z::r) (leny)
  have h2 := fetchAt (i:=2) (j:=17) (F:=fun U V => []::[]::U::[]::[]::m::[]::[]::[]::[]::w::n::[]::[]::[]::[]::[]::V::g::o::z::r)
    ⟨fun V => ⟨[[],[]],[]::[]::m::[]::[]::[]::[]::w::n::[]::[]::[]::[]::[]::V::g::o::z::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],[],m,[],[],[],[],w,n,[],[],[],[],[]],g::o::z::r,rfl,fun _ => rfl⟩⟩ (y) ([]) (leny)
  have h3 := twinOk (i:=16) (j:=7) (F:=fun U V => []::[]::[]::[]::m::[]::[]::V::[]::w::n::[]::[]::[]::[]::[]::U::g::o::z::r)
    ⟨fun V => ⟨[[],[],[],[],m,[],[],V,[],w,n,[],[],[],[],[]],g::o::z::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[],[],m,[],[]],[]::w::n::[]::[]::[]::[]::[]::U::g::o::z::r,rfl,fun _ => rfl⟩⟩
    (y) ([]) (leny)
  have h4 := twinOk (i:=17) (j:=6) (F:=fun U V => []::[]::[]::[]::m::[]::V::y::[]::w::n::[]::[]::[]::[]::[]::y::U::o::z::r)
    ⟨fun V => ⟨[[],[],[],[],m,[],V,y,[],w,n,[],[],[],[],[],y],o::z::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[],[],m,[]],y::[]::w::n::[]::[]::[]::[]::[]::y::U::o::z::r,rfl,fun _ => rfl⟩⟩
    (g) ([]) (leng)
  have h5 := twinOk (i:=18) (j:=12) (F:=fun U V => []::[]::[]::[]::m::[]::g::y::[]::w::n::[]::V::[]::[]::[]::y::g::U::z::r)
    ⟨fun V => ⟨[[],[],[],[],m,[],g,y,[],w,n,[],V,[],[],[],y,g],z::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[],[],m,[],g,y,[],w,n,[]],[]::[]::[]::y::g::U::z::r,rfl,fun _ => rfl⟩⟩
    (o) ([]) (leno)
  have h6 := saveAt (i:=5) (j:=2) (F:=fun U V => []::[]::V::[]::[]::U::[]::g::y::[]::w::n::[]::o::[]::[]::[]::y::g::o::z::r)
    ⟨fun V => ⟨[[],[],V,[],[]],[]::g::y::[]::w::n::[]::o::[]::[]::[]::y::g::o::z::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::U::[]::g::y::[]::w::n::[]::o::[]::[]::[]::y::g::o::z::r,rfl,fun _ => rfl⟩⟩ (m) ([]) (lenm)
  have h7 := clearAt [[],[],packetWord (m) ([]),[],[]] (m) ([]::g::y::[]::w::n::[]::o::[]::[]::[]::y::g::o::z::r) (lenm)
  have h8 := fetchAt (i:=2) (j:=14) (F:=fun U V => []::[]::U::[]::[]::[]::[]::g::y::[]::w::n::[]::o::V::[]::[]::y::g::o::z::r)
    ⟨fun V => ⟨[[],[]],[]::[]::[]::[]::g::y::[]::w::n::[]::o::V::[]::[]::y::g::o::z::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],[],[],[],g,y,[],w,n,[],o],[]::[]::y::g::o::z::r,rfl,fun _ => rfl⟩⟩ (m) ([]) (lenm)
  have h9 := saveAt (i:=10) (j:=2) (F:=fun U V => []::[]::V::[]::[]::[]::[]::g::y::[]::U::n::[]::o::m::[]::[]::y::g::o::z::r)
    ⟨fun V => ⟨[[],[],V,[],[],[],[],g,y,[]],n::[]::o::m::[]::[]::y::g::o::z::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::[]::[]::g::y::[]::U::n::[]::o::m::[]::[]::y::g::o::z::r,rfl,fun _ => rfl⟩⟩ (w) ([]) (lenw)
  have h10 := clearAt [[],[],packetWord (w) ([]),[],[],[],[],g,y,[]] (w) (n::[]::o::m::[]::[]::y::g::o::z::r) (lenw)
  have h11 := fetchAt (i:=2) (j:=15) (F:=fun U V => []::[]::U::[]::[]::[]::[]::g::y::[]::[]::n::[]::o::m::V::[]::y::g::o::z::r)
    ⟨fun V => ⟨[[],[]],[]::[]::[]::[]::g::y::[]::[]::n::[]::o::m::V::[]::y::g::o::z::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],[],[],[],g,y,[],[],n,[],o,m],[]::y::g::o::z::r,rfl,fun _ => rfl⟩⟩ (w) ([]) (lenw)
  have h12 := saveAt (i:=11) (j:=2) (F:=fun U V => []::[]::V::[]::[]::[]::[]::g::y::[]::[]::U::[]::o::m::w::[]::y::g::o::z::r)
    ⟨fun V => ⟨[[],[],V,[],[],[],[],g,y,[],[]],[]::o::m::w::[]::y::g::o::z::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::[]::[]::g::y::[]::[]::U::[]::o::m::w::[]::y::g::o::z::r,rfl,fun _ => rfl⟩⟩ (n) ([]) (lenn)
  have h13 := clearAt [[],[],packetWord (n) ([]),[],[],[],[],g,y,[],[]] (n) ([]::o::m::w::[]::y::g::o::z::r) (lenn)
  have h14 := fetchAt (i:=2) (j:=16) (F:=fun U V => []::[]::U::[]::[]::[]::[]::g::y::[]::[]::[]::[]::o::m::w::V::y::g::o::z::r)
    ⟨fun V => ⟨[[],[]],[]::[]::[]::[]::g::y::[]::[]::[]::[]::o::m::w::V::y::g::o::z::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],[],[],[],g,y,[],[],[],[],o,m,w],y::g::o::z::r,rfl,fun _ => rfl⟩⟩ (n) ([]) (lenn)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10.next (h11.next (h12.next (h13.next (h14))))))))))))))
#print axioms LoadOk
end SatReview.Gen.Hist.VM.SurveyVotes
