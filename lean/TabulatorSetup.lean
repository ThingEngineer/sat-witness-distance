import TabulatorCopies
namespace SatReview.Gen.Hist.VM.Tabulator
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def SetupCode := spill 1 2 ;; wipe 1 ;; fetch 2 23 ;; wipe 8 ;; wipe 9 ;; wipe 10 ;; Start.twin 19 20 ;; Start.twin 18 21
def Setup : Flow.Piece := ⟨SetupCode.code,Forge.price SetupCode⟩
def SetupInput (y b w n t u k c : Bits) (r : Bank) :=
  []::y::[]::[]::[]::[]::[]::[]::b::w::n::[]::[]::[]::[]::[]::[]::t::u::k::[]::[]::c::[]::r
theorem SetupOk (y b w n t u k c : Bits) (r : Bank) :
    Executes Setup (SetupInput y b w n t u k c r)
      ([]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::t::u::k::k::u::c::y::r) := by
  let bank0 := SetupInput y b w n t u k c r
  let d := Flow.mass bank0
  have leny : y.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenb : b.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenw : w.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenn : n.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenk : k.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenu : u.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=SetupCode)
  have h0 := saveAt (i:=1) (j:=2) (F:=fun U V => []::U::V::[]::[]::[]::[]::[]::b::w::n::[]::[]::[]::[]::[]::[]::t::u::k::[]::[]::c::[]::r)
    ⟨fun V => ⟨[[]],V::[]::[]::[]::[]::[]::b::w::n::[]::[]::[]::[]::[]::[]::t::u::k::[]::[]::c::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],U],[]::[]::[]::[]::[]::b::w::n::[]::[]::[]::[]::[]::[]::t::u::k::[]::[]::c::[]::r,rfl,fun _ => rfl⟩⟩ (y) ([]) (leny)
  have h1 := clearAt [[]] (y) (packetWord (y) ([])::[]::[]::[]::[]::[]::b::w::n::[]::[]::[]::[]::[]::[]::t::u::k::[]::[]::c::[]::r) (leny)
  have h2 := fetchAt (i:=2) (j:=23) (F:=fun U V => []::[]::U::[]::[]::[]::[]::[]::b::w::n::[]::[]::[]::[]::[]::[]::t::u::k::[]::[]::c::V::r)
    ⟨fun V => ⟨[[],[]],[]::[]::[]::[]::[]::b::w::n::[]::[]::[]::[]::[]::[]::t::u::k::[]::[]::c::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],[],[],[],[],b,w,n,[],[],[],[],[],[],t,u,k,[],[],c],r,rfl,fun _ => rfl⟩⟩ (y) ([]) (leny)
  have h3 := clearAt [[],[],[],[],[],[],[],[]] (b) (w::n::[]::[]::[]::[]::[]::[]::t::u::k::[]::[]::c::y::r) (lenb)
  have h4 := clearAt [[],[],[],[],[],[],[],[],[]] (w) (n::[]::[]::[]::[]::[]::[]::t::u::k::[]::[]::c::y::r) (lenw)
  have h5 := clearAt [[],[],[],[],[],[],[],[],[],[]] (n) ([]::[]::[]::[]::[]::[]::t::u::k::[]::[]::c::y::r) (lenn)
  have h6 := twinOk (i:=18) (j:=19) (F:=fun U V => []::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::t::u::U::V::[]::c::y::r)
    ⟨fun V => ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],t,u],V::[]::c::y::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],t,u,U],[]::c::y::r,rfl,fun _ => rfl⟩⟩
    (k) ([]) (lenk)
  have h7 := twinOk (i:=17) (j:=20) (F:=fun U V => []::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::t::U::k::k::V::c::y::r)
    ⟨fun V => ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],t],k::k::V::c::y::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],t,U,k,k],c::y::r,rfl,fun _ => rfl⟩⟩
    (u) ([]) (lenu)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7)))))))
#print axioms SetupOk
end SatReview.Gen.Hist.VM.Tabulator
