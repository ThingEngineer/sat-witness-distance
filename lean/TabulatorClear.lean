import TabulatorDevice
namespace SatReview.Gen.Hist.VM.Tabulator
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def ClearCode := spill 0 4 ;; wipe 0 ;; fetch 4 24 ;; spill 1 4 ;; wipe 1 ;; fetch 4 25 ;; wipe 2 ;; spill 3 2 ;; wipe 3 ;; fetch 2 26 ;; spill 28 2 ;; wipe 28 ;; fetch 2 1 ;; wipe 30
def Clear : Flow.Piece := ⟨ClearCode.code,Forge.price ClearCode⟩
def ClearInput (g i j x y w : Bits) (r : Bank) :=
  g::i::j::x::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::y::[]::w::r
theorem ClearOk (g i j x y w : Bits) (r : Bank) :
    Executes Clear (ClearInput g i j x y w r)
      ([]::y::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::g::i::x::[]::[]::[]::[]::r) := by
  let bank0 := ClearInput g i j x y w r
  let d := Flow.mass bank0
  have leng : g.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leni : i.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenj : j.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenx : x.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leny : y.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenw : w.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=ClearCode)
  have h0 := saveAt (i:=0) (j:=4) (F:=fun U V => U::i::j::x::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::y::[]::w::r)
    ⟨fun V => ⟨[],i::j::x::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::y::[]::w::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,i,j,x],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::y::[]::w::r,rfl,fun _ => rfl⟩⟩ (g) ([]) (leng)
  have h1 := clearAt [] (g) (i::j::x::packetWord (g) ([])::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::y::[]::w::r) (leng)
  have h2 := fetchAt (i:=4) (j:=24) (F:=fun U V => []::i::j::x::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::V::[]::[]::[]::y::[]::w::r)
    ⟨fun V => ⟨[[],i,j,x],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::V::[]::[]::[]::y::[]::w::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],i,j,x,U,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],[]::[]::[]::y::[]::w::r,rfl,fun _ => rfl⟩⟩ (g) ([]) (leng)
  have h3 := saveAt (i:=1) (j:=4) (F:=fun U V => []::U::j::x::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::g::[]::[]::[]::y::[]::w::r)
    ⟨fun V => ⟨[[]],j::x::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::g::[]::[]::[]::y::[]::w::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],U,j,x],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::g::[]::[]::[]::y::[]::w::r,rfl,fun _ => rfl⟩⟩ (i) ([]) (leni)
  have h4 := clearAt [[]] (i) (j::x::packetWord (i) ([])::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::g::[]::[]::[]::y::[]::w::r) (leni)
  have h5 := fetchAt (i:=4) (j:=25) (F:=fun U V => []::[]::j::x::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::g::V::[]::[]::y::[]::w::r)
    ⟨fun V => ⟨[[],[],j,x],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::g::V::[]::[]::y::[]::w::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],j,x,U,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],g],[]::[]::y::[]::w::r,rfl,fun _ => rfl⟩⟩ (i) ([]) (leni)
  have h6 := clearAt [[],[]] (j) (x::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::g::i::[]::[]::y::[]::w::r) (lenj)
  have h7 := saveAt (i:=3) (j:=2) (F:=fun U V => []::[]::V::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::g::i::[]::[]::y::[]::w::r)
    ⟨fun V => ⟨[[],[],V],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::g::i::[]::[]::y::[]::w::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::g::i::[]::[]::y::[]::w::r,rfl,fun _ => rfl⟩⟩ (x) ([]) (lenx)
  have h8 := clearAt [[],[],packetWord (x) ([])] (x) ([]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::g::i::[]::[]::y::[]::w::r) (lenx)
  have h9 := fetchAt (i:=2) (j:=26) (F:=fun U V => []::[]::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::g::i::V::[]::y::[]::w::r)
    ⟨fun V => ⟨[[],[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::g::i::V::[]::y::[]::w::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],g,i],[]::y::[]::w::r,rfl,fun _ => rfl⟩⟩ (x) ([]) (lenx)
  have h10 := saveAt (i:=28) (j:=2) (F:=fun U V => []::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::g::i::x::[]::U::[]::w::r)
    ⟨fun V => ⟨[[],[],V,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],g,i,x,[]],[]::w::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::g::i::x::[]::U::[]::w::r,rfl,fun _ => rfl⟩⟩ (y) ([]) (leny)
  have h11 := clearAt [[],[],packetWord (y) ([]),[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],g,i,x,[]] (y) ([]::w::r) (leny)
  have h12 := fetchAt (i:=2) (j:=1) (F:=fun U V => []::V::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::g::i::x::[]::[]::[]::w::r)
    ⟨fun V => ⟨[[],V],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::g::i::x::[]::[]::[]::w::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[]],U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::g::i::x::[]::[]::[]::w::r,rfl,fun _ => rfl⟩⟩ (y) ([]) (leny)
  have h13 := clearAt [[],y,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],g,i,x,[],[],[]] (w) (r) (lenw)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10.next (h11.next (h12.next (h13)))))))))))))
#print axioms ClearOk
end SatReview.Gen.Hist.VM.Tabulator
