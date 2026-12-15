import CrossKeep
namespace SatReview.Gen.Hist.VM.Cross
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def CleanCode := wipe 10 ;; wipe 14 ;; wipe 16 ;; wipe 18 ;; wipe 19 ;; spill 0 2 ;; wipe 0 ;; fetch 2 10 ;; spill 1 2 ;; wipe 1 ;; fetch 2 11
def Clean : Flow.Piece := ⟨CleanCode.code,Forge.price CleanCode⟩
def CleanInput (g i low s c v y z o t u q m x j : Bits) (r : Bank) :=
  g::i::[]::[]::[]::[]::[]::[]::low::[]::s::[]::[]::[]::c::[]::v::[]::v::y::z::o::t::u::q::m::x::j::r
theorem CleanOk (g i low s c v y z o t u q m x j : Bits) (r : Bank) :
    Executes Clean (CleanInput g i low s c v y z o t u q m x j r)
      ([]::[]::[]::[]::[]::[]::[]::[]::low::[]::g::i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::q::m::x::j::r) := by
  let bank0 := CleanInput g i low s c v y z o t u q m x j r
  let d := Flow.mass bank0
  have lens : s.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenc : c.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenv : v.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leny : y.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leng : g.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leni : i.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=CleanCode)
  have h0 := clearAt [g,i,[],[],[],[],[],[],low,[]] (s) ([]::[]::[]::c::[]::v::[]::v::y::z::o::t::u::q::m::x::j::r) (lens)
  have h1 := clearAt [g,i,[],[],[],[],[],[],low,[],[],[],[],[]] (c) ([]::v::[]::v::y::z::o::t::u::q::m::x::j::r) (lenc)
  have h2 := clearAt [g,i,[],[],[],[],[],[],low,[],[],[],[],[],[],[]] (v) ([]::v::y::z::o::t::u::q::m::x::j::r) (lenv)
  have h3 := clearAt [g,i,[],[],[],[],[],[],low,[],[],[],[],[],[],[],[],[]] (v) (y::z::o::t::u::q::m::x::j::r) (lenv)
  have h4 := clearAt [g,i,[],[],[],[],[],[],low,[],[],[],[],[],[],[],[],[],[]] (y) (z::o::t::u::q::m::x::j::r) (leny)
  have h5 := saveAt (i:=0) (j:=2) (F:=fun U V => U::i::V::[]::[]::[]::[]::[]::low::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::q::m::x::j::r)
    ⟨fun V => ⟨[],i::V::[]::[]::[]::[]::[]::low::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::q::m::x::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,i],[]::[]::[]::[]::[]::low::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::q::m::x::j::r,rfl,fun _ => rfl⟩⟩ (g) ([]) (leng)
  have h6 := clearAt [] (g) (i::packetWord (g) ([])::[]::[]::[]::[]::[]::low::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::q::m::x::j::r) (leng)
  have h7 := fetchAt (i:=2) (j:=10) (F:=fun U V => []::i::U::[]::[]::[]::[]::[]::low::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::q::m::x::j::r)
    ⟨fun V => ⟨[[],i],[]::[]::[]::[]::[]::low::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::q::m::x::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],i,U,[],[],[],[],[],low,[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::q::m::x::j::r,rfl,fun _ => rfl⟩⟩ (g) ([]) (leng)
  have h8 := saveAt (i:=1) (j:=2) (F:=fun U V => []::U::V::[]::[]::[]::[]::[]::low::[]::g::[]::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::q::m::x::j::r)
    ⟨fun V => ⟨[[]],V::[]::[]::[]::[]::[]::low::[]::g::[]::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::q::m::x::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],U],[]::[]::[]::[]::[]::low::[]::g::[]::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::q::m::x::j::r,rfl,fun _ => rfl⟩⟩ (i) ([]) (leni)
  have h9 := clearAt [[]] (i) (packetWord (i) ([])::[]::[]::[]::[]::[]::low::[]::g::[]::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::q::m::x::j::r) (leni)
  have h10 := fetchAt (i:=2) (j:=11) (F:=fun U V => []::[]::U::[]::[]::[]::[]::[]::low::[]::g::V::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::q::m::x::j::r)
    ⟨fun V => ⟨[[],[]],[]::[]::[]::[]::[]::low::[]::g::V::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::q::m::x::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],[],[],[],[],low,[],g],[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::q::m::x::j::r,rfl,fun _ => rfl⟩⟩ (i) ([]) (leni)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10))))))))))
#print axioms CleanOk
end SatReview.Gen.Hist.VM.Cross
