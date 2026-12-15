import ActiveLoad
namespace SatReview.Gen.Hist.VM.Active
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def CleanCode := spill 1 3 ;; wipe 1 ;; fetch 3 26 ;; spill 2 3 ;; wipe 2 ;; fetch 3 23 ;; spill 7 2 ;; wipe 7 ;; fetch 2 21 ;; wipe 8 ;; wipe 9 ;; wipe 10
def Clean : Flow.Piece := ⟨CleanCode.code,Forge.price CleanCode⟩
def CleanInput (y t p s a n k m u g o w : Bits) (r : Bank) :=
  []::y::t::[]::[]::[]::[]::p::s::a::n::k::m::u::g::o::w::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
theorem CleanOk (y t p s a n k m u g o w : Bits) (r : Bank) :
    Executes Clean (CleanInput y t p s a n k m u g o w r)
      ([]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::k::m::u::g::o::w::[]::[]::[]::[]::p::[]::t::[]::[]::y::[]::[]::[]::[]::[]::[]::r) := by
  let bank0 := CleanInput y t p s a n k m u g o w r
  let d := Flow.mass bank0
  have leny : y.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lent : t.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenp : p.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lens : s.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lena : a.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenn : n.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=CleanCode)
  have h0 := saveAt (i:=1) (j:=3) (F:=fun U V => []::U::t::V::[]::[]::[]::p::s::a::n::k::m::u::g::o::w::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[[]],t::V::[]::[]::[]::p::s::a::n::k::m::u::g::o::w::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],U,t],[]::[]::[]::p::s::a::n::k::m::u::g::o::w::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (y) ([]) (leny)
  have h1 := clearAt [[]] (y) (t::packetWord (y) ([])::[]::[]::[]::p::s::a::n::k::m::u::g::o::w::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r) (leny)
  have h2 := fetchAt (i:=3) (j:=26) (F:=fun U V => []::[]::t::U::[]::[]::[]::p::s::a::n::k::m::u::g::o::w::[]::[]::[]::[]::[]::[]::[]::[]::[]::V::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[[],[],t],[]::[]::[]::p::s::a::n::k::m::u::g::o::w::[]::[]::[]::[]::[]::[]::[]::[]::[]::V::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],t,U,[],[],[],p,s,a,n,k,m,u,g,o,w,[],[],[],[],[],[],[],[],[]],[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (y) ([]) (leny)
  have h3 := saveAt (i:=2) (j:=3) (F:=fun U V => []::[]::U::V::[]::[]::[]::p::s::a::n::k::m::u::g::o::w::[]::[]::[]::[]::[]::[]::[]::[]::[]::y::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[[],[]],V::[]::[]::[]::p::s::a::n::k::m::u::g::o::w::[]::[]::[]::[]::[]::[]::[]::[]::[]::y::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U],[]::[]::[]::p::s::a::n::k::m::u::g::o::w::[]::[]::[]::[]::[]::[]::[]::[]::[]::y::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (t) ([]) (lent)
  have h4 := clearAt [[],[]] (t) (packetWord (t) ([])::[]::[]::[]::p::s::a::n::k::m::u::g::o::w::[]::[]::[]::[]::[]::[]::[]::[]::[]::y::[]::[]::[]::[]::[]::[]::r) (lent)
  have h5 := fetchAt (i:=3) (j:=23) (F:=fun U V => []::[]::[]::U::[]::[]::[]::p::s::a::n::k::m::u::g::o::w::[]::[]::[]::[]::[]::[]::V::[]::[]::y::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[[],[],[]],[]::[]::[]::p::s::a::n::k::m::u::g::o::w::[]::[]::[]::[]::[]::[]::V::[]::[]::y::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[],U,[],[],[],p,s,a,n,k,m,u,g,o,w,[],[],[],[],[],[]],[]::[]::y::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (t) ([]) (lent)
  have h6 := saveAt (i:=7) (j:=2) (F:=fun U V => []::[]::V::[]::[]::[]::[]::U::s::a::n::k::m::u::g::o::w::[]::[]::[]::[]::[]::[]::t::[]::[]::y::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[[],[],V,[],[],[],[]],s::a::n::k::m::u::g::o::w::[]::[]::[]::[]::[]::[]::t::[]::[]::y::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::[]::[]::U::s::a::n::k::m::u::g::o::w::[]::[]::[]::[]::[]::[]::t::[]::[]::y::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (p) ([]) (lenp)
  have h7 := clearAt [[],[],packetWord (p) ([]),[],[],[],[]] (p) (s::a::n::k::m::u::g::o::w::[]::[]::[]::[]::[]::[]::t::[]::[]::y::[]::[]::[]::[]::[]::[]::r) (lenp)
  have h8 := fetchAt (i:=2) (j:=21) (F:=fun U V => []::[]::U::[]::[]::[]::[]::[]::s::a::n::k::m::u::g::o::w::[]::[]::[]::[]::V::[]::t::[]::[]::y::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[[],[]],[]::[]::[]::[]::[]::s::a::n::k::m::u::g::o::w::[]::[]::[]::[]::V::[]::t::[]::[]::y::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],[],[],[],[],s,a,n,k,m,u,g,o,w,[],[],[],[]],[]::t::[]::[]::y::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (p) ([]) (lenp)
  have h9 := clearAt [[],[],[],[],[],[],[],[]] (s) (a::n::k::m::u::g::o::w::[]::[]::[]::[]::p::[]::t::[]::[]::y::[]::[]::[]::[]::[]::[]::r) (lens)
  have h10 := clearAt [[],[],[],[],[],[],[],[],[]] (a) (n::k::m::u::g::o::w::[]::[]::[]::[]::p::[]::t::[]::[]::y::[]::[]::[]::[]::[]::[]::r) (lena)
  have h11 := clearAt [[],[],[],[],[],[],[],[],[],[]] (n) (k::m::u::g::o::w::[]::[]::[]::[]::p::[]::t::[]::[]::y::[]::[]::[]::[]::[]::[]::r) (lenn)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10.next (h11)))))))))))
#print axioms CleanOk
end SatReview.Gen.Hist.VM.Active
