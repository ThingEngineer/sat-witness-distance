import CrossClean
namespace SatReview.Gen.Hist.VM.Cross
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def FitCode := spill 24 2 ;; wipe 24 ;; fetch 2 0 ;; spill 8 2 ;; wipe 8 ;; fetch 2 1 ;; Start.twin 25 4 ;; put 4 true ;; Start.twin 27 5 ;; put 6 false ;; put 7 false
def Fit : Flow.Piece := ⟨FitCode.code,Forge.price FitCode⟩
def FitInput (low g i z o t u q m x j : Bits) (r : Bank) :=
  []::[]::[]::[]::[]::[]::[]::[]::low::[]::g::i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::q::m::x::j::r
theorem FitOk (low g i z o t u q m x j : Bits) (r : Bank) :
    Executes Fit (FitInput low g i z o t u q m x j r)
      (q::low::[]::[]::(true::m)::j::(false::[])::(false::[])::[]::[]::g::i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::j::r) := by
  let bank0 := FitInput low g i z o t u q m x j r
  let d := Flow.mass bank0
  have lenq : q.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenlow : low.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenm : m.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenj : j.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=FitCode)
  have h0 := saveAt (i:=24) (j:=2) (F:=fun U V => []::[]::V::[]::[]::[]::[]::[]::low::[]::g::i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::U::m::x::j::r)
    ⟨fun V => ⟨[[],[],V,[],[],[],[],[],low,[],g,i,[],[],[],[],[],[],[],[],z,o,t,u],m::x::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::[]::[]::[]::low::[]::g::i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::U::m::x::j::r,rfl,fun _ => rfl⟩⟩ (q) ([]) (lenq)
  have h1 := clearAt [[],[],packetWord (q) ([]),[],[],[],[],[],low,[],g,i,[],[],[],[],[],[],[],[],z,o,t,u] (q) (m::x::j::r) (lenq)
  have h2 := fetchAt (i:=2) (j:=0) (F:=fun U V => V::[]::U::[]::[]::[]::[]::[]::low::[]::g::i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::j::r)
    ⟨fun V => ⟨[V,[]],[]::[]::[]::[]::[]::low::[]::g::i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[],[]::U::[]::[]::[]::[]::[]::low::[]::g::i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::j::r,rfl,fun _ => rfl⟩⟩ (q) ([]) (lenq)
  have h3 := saveAt (i:=8) (j:=2) (F:=fun U V => q::[]::V::[]::[]::[]::[]::[]::U::[]::g::i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::j::r)
    ⟨fun V => ⟨[q,[],V,[],[],[],[],[]],[]::g::i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[q,[]],[]::[]::[]::[]::[]::U::[]::g::i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::j::r,rfl,fun _ => rfl⟩⟩ (low) ([]) (lenlow)
  have h4 := clearAt [q,[],packetWord (low) ([]),[],[],[],[],[]] (low) ([]::g::i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::j::r) (lenlow)
  have h5 := fetchAt (i:=2) (j:=1) (F:=fun U V => q::V::U::[]::[]::[]::[]::[]::[]::[]::g::i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::j::r)
    ⟨fun V => ⟨[q,V],[]::[]::[]::[]::[]::[]::[]::g::i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[q],U::[]::[]::[]::[]::[]::[]::[]::g::i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::j::r,rfl,fun _ => rfl⟩⟩ (low) ([]) (lenlow)
  have h6 := twinOk (i:=24) (j:=3) (F:=fun U V => low::[]::[]::V::[]::[]::[]::[]::[]::g::i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::U::x::j::r)
    ⟨fun V => ⟨[low,[],[],V,[],[],[],[],[],g,i,[],[],[],[],[],[],[],[],z,o,t,u,[]],x::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[low,[],[]],[]::[]::[]::[]::[]::g::i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::U::x::j::r,rfl,fun _ => rfl⟩⟩
    (m) (q) (lenm)
  have h7 := write d [q,low,[],[]] (m) ([]::[]::[]::[]::[]::g::i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::j::r) true
  have h8 := twinOk (i:=26) (j:=4) (F:=fun U V => low::[]::[]::(true::m)::V::[]::[]::[]::[]::g::i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::U::r)
    ⟨fun V => ⟨[low,[],[],(true::m),V,[],[],[],[],g,i,[],[],[],[],[],[],[],[],z,o,t,u,[],m,x],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[low,[],[],(true::m)],[]::[]::[]::[]::g::i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::U::r,rfl,fun _ => rfl⟩⟩
    (j) (q) (lenj)
  have h9 := write d [q,low,[],[],(true::m),j] ([]) ([]::[]::[]::g::i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::j::r) false
  have h10 := write d [q,low,[],[],(true::m),j,(false::[])] ([]) ([]::[]::g::i::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::u::[]::m::x::j::r) false
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9.next (h10))))))))))
#print axioms FitOk
end SatReview.Gen.Hist.VM.Cross
