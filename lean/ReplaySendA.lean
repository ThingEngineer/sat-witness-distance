import ReplayReverseRun
namespace SatReview.Gen.Hist.VM.Replay
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def SendACode := spill 12 2 ;; wipe 12 ;; fetch 2 17 ;; spill 10 2 ;; wipe 10 ;; fetch 2 18 ;; spill 15 2 ;; wipe 15 ;; fetch 2 7 ;; put 18 true
def SendA : Flow.Piece := ⟨SendACode.code,Forge.price SendACode⟩
def SendAInput (g i z o m x j f u : Bits) (r : Bank) :=
  g::i::[]::[]::z::o::[]::[]::[]::[]::m::[]::x::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r
theorem SendAOk (g i z o m x j f u : Bits) (r : Bank) :
    Executes SendA (SendAInput g i z o m x j f u r)
      (g::i::[]::[]::z::o::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::x::(true::m)::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r) := by
  let bank0 := SendAInput g i z o m x j f u r
  let d := Flow.mass bank0
  have lenx : x.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenm : m.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenj : j.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=SendACode)
  have h0 := saveAt (i:=12) (j:=2) (F:=fun U V => g::i::V::[]::z::o::[]::[]::[]::[]::m::[]::U::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r)
    ⟨fun V => ⟨[g,i,V,[],z,o,[],[],[],[],m,[]],[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::z::o::[]::[]::[]::[]::m::[]::U::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩⟩ (x) ([]) (lenx)
  have h1 := clearAt [g,i,packetWord (x) ([]),[],z,o,[],[],[],[],m,[]] (x) ([]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r) (lenx)
  have h2 := fetchAt (i:=2) (j:=17) (F:=fun U V => g::i::U::[]::z::o::[]::[]::[]::[]::m::[]::[]::[]::[]::j::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r)
    ⟨fun V => ⟨[g,i],[]::z::o::[]::[]::[]::[]::m::[]::[]::[]::[]::j::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],z,o,[],[],[],[],m,[],[],[],[],j,[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩⟩ (x) ([]) (lenx)
  have h3 := saveAt (i:=10) (j:=2) (F:=fun U V => g::i::V::[]::z::o::[]::[]::[]::[]::U::[]::[]::[]::[]::j::[]::x::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r)
    ⟨fun V => ⟨[g,i,V,[],z,o,[],[],[],[]],[]::[]::[]::[]::j::[]::x::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::z::o::[]::[]::[]::[]::U::[]::[]::[]::[]::j::[]::x::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩⟩ (m) ([]) (lenm)
  have h4 := clearAt [g,i,packetWord (m) ([]),[],z,o,[],[],[],[]] (m) ([]::[]::[]::[]::j::[]::x::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r) (lenm)
  have h5 := fetchAt (i:=2) (j:=18) (F:=fun U V => g::i::U::[]::z::o::[]::[]::[]::[]::[]::[]::[]::[]::[]::j::[]::x::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r)
    ⟨fun V => ⟨[g,i],[]::z::o::[]::[]::[]::[]::[]::[]::[]::[]::[]::j::[]::x::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],z,o,[],[],[],[],[],[],[],[],[],j,[],x],[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩⟩ (m) ([]) (lenm)
  have h6 := saveAt (i:=15) (j:=2) (F:=fun U V => g::i::V::[]::z::o::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r)
    ⟨fun V => ⟨[g,i,V,[],z,o,[],[],[],[],[],[],[],[],[]],[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::z::o::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩⟩ (j) ([]) (lenj)
  have h7 := clearAt [g,i,packetWord (j) ([]),[],z,o,[],[],[],[],[],[],[],[],[]] (j) ([]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r) (lenj)
  have h8 := fetchAt (i:=2) (j:=7) (F:=fun U V => g::i::U::[]::z::o::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r)
    ⟨fun V => ⟨[g,i],[]::z::o::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],z,o,[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r,rfl,fun _ => rfl⟩⟩ (j) ([]) (lenj)
  have h9 := write d [g,i,[],[],z,o,[],j,[],[],[],[],[],[],[],[],[],x] (m) ([]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r) true
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9)))))))))
#print axioms SendAOk
end SatReview.Gen.Hist.VM.Replay
