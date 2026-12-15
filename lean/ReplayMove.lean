import ReplayExtract
namespace SatReview.Gen.Hist.VM.Replay
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def MoveCode := spill 11 2 ;; wipe 11 ;; fetch 2 28 ;; spill 12 2 ;; wipe 12 ;; fetch 2 29 ;; put 10 false
def Move : Flow.Piece := ⟨MoveCode.code,Forge.price MoveCode⟩
def MoveInput (g i z o f u b j : Bits) (r : Bank) :=
  g::i::[]::[]::z::o::[]::[]::[]::[]::[]::f::u::[]::b::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
theorem MoveOk (g i z o f u b j : Bits) (r : Bank) :
    Executes Move (MoveInput g i z o f u b j r)
      (g::i::[]::[]::z::o::[]::[]::[]::[]::(false::[])::[]::[]::[]::b::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r) := by
  let bank0 := MoveInput g i z o f u b j r
  let d := Flow.mass bank0
  have lenf : f.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenu : u.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=MoveCode)
  have h0 := saveAt (i:=11) (j:=2) (F:=fun U V => g::i::V::[]::z::o::[]::[]::[]::[]::[]::U::u::[]::b::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[g,i,V,[],z,o,[],[],[],[],[]],u::[]::b::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::z::o::[]::[]::[]::[]::[]::U::u::[]::b::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (f) ([]) (lenf)
  have h1 := clearAt [g,i,packetWord (f) ([]),[],z,o,[],[],[],[],[]] (f) (u::[]::b::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r) (lenf)
  have h2 := fetchAt (i:=2) (j:=28) (F:=fun U V => g::i::U::[]::z::o::[]::[]::[]::[]::[]::[]::u::[]::b::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::V::[]::r)
    ⟨fun V => ⟨[g,i],[]::z::o::[]::[]::[]::[]::[]::[]::u::[]::b::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::V::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],z,o,[],[],[],[],[],[],u,[],b,j,[],[],[],[],[],[],[],[],[],[],[],[]],[]::r,rfl,fun _ => rfl⟩⟩ (f) ([]) (lenf)
  have h3 := saveAt (i:=12) (j:=2) (F:=fun U V => g::i::V::[]::z::o::[]::[]::[]::[]::[]::[]::U::[]::b::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r)
    ⟨fun V => ⟨[g,i,V,[],z,o,[],[],[],[],[],[]],[]::b::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],[]::z::o::[]::[]::[]::[]::[]::[]::U::[]::b::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩⟩ (u) ([]) (lenu)
  have h4 := clearAt [g,i,packetWord (u) ([]),[],z,o,[],[],[],[],[],[]] (u) ([]::b::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r) (lenu)
  have h5 := fetchAt (i:=2) (j:=29) (F:=fun U V => g::i::U::[]::z::o::[]::[]::[]::[]::[]::[]::[]::[]::b::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::V::r)
    ⟨fun V => ⟨[g,i],[]::z::o::[]::[]::[]::[]::[]::[]::[]::[]::b::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U,[],z,o,[],[],[],[],[],[],[],[],b,j,[],[],[],[],[],[],[],[],[],[],[],[],f],r,rfl,fun _ => rfl⟩⟩ (u) ([]) (lenu)
  have h6 := write d [g,i,[],[],z,o,[],[],[],[]] ([]) ([]::[]::[]::b::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r) false
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6))))))
#print axioms MoveOk
end SatReview.Gen.Hist.VM.Replay
