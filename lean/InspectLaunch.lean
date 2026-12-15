import InspectLoadB
namespace SatReview.Gen.Hist.VM.Inspect
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def LaunchCode := spill 4 6 ;; wipe 4 ;; fetch 6 3 ;; spill 5 6 ;; wipe 5 ;; fetch 6 2 ;; spill 12 6 ;; wipe 12 ;; fetch 6 4 ;; Start.twin 28 8
def Launch : Flow.Piece := ⟨LaunchCode.code,Forge.price LaunchCode⟩
def LaunchInput (g i z o x j f : Bits) (r : Bank) :=
  g::i::[]::[]::z::o::[]::[]::[]::[]::[]::[]::x::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r
theorem LaunchOk (g i z o x j f : Bits) (r : Bank) :
    Executes Launch (LaunchInput g i z o x j f r)
      (g::i::o::z::x::[]::[]::[]::f::[]::[]::[]::[]::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r) := by
  let bank0 := LaunchInput g i z o x j f r
  let d := Flow.mass bank0
  have lenz : z.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leno : o.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenx : x.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenf : f.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=LaunchCode)
  have h0 := saveAt (i:=4) (j:=6) (F:=fun U V => g::i::[]::[]::U::o::V::[]::[]::[]::[]::[]::x::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r)
    ⟨fun V => ⟨[g,i,[],[]],o::V::[]::[]::[]::[]::[]::x::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,[],[],U,o],[]::[]::[]::[]::[]::x::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  have h1 := clearAt [g,i,[],[]] (z) (o::packetWord (z) ([])::[]::[]::[]::[]::[]::x::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r) (lenz)
  have h2 := fetchAt (i:=6) (j:=3) (F:=fun U V => g::i::[]::V::[]::o::U::[]::[]::[]::[]::[]::x::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r)
    ⟨fun V => ⟨[g,i,[],V,[],o],[]::[]::[]::[]::[]::x::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,[]],[]::o::U::[]::[]::[]::[]::[]::x::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩⟩ (z) ([]) (lenz)
  have h3 := saveAt (i:=5) (j:=6) (F:=fun U V => g::i::[]::z::[]::U::V::[]::[]::[]::[]::[]::x::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r)
    ⟨fun V => ⟨[g,i,[],z,[]],V::[]::[]::[]::[]::[]::x::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,[],z,[],U],[]::[]::[]::[]::[]::x::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  have h4 := clearAt [g,i,[],z,[]] (o) (packetWord (o) ([])::[]::[]::[]::[]::[]::x::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r) (leno)
  have h5 := fetchAt (i:=6) (j:=2) (F:=fun U V => g::i::V::z::[]::[]::U::[]::[]::[]::[]::[]::x::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r)
    ⟨fun V => ⟨[g,i,V,z,[],[]],[]::[]::[]::[]::[]::x::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i],z::[]::[]::U::[]::[]::[]::[]::[]::x::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩⟩ (o) ([]) (leno)
  have h6 := saveAt (i:=12) (j:=6) (F:=fun U V => g::i::o::z::[]::[]::V::[]::[]::[]::[]::[]::U::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r)
    ⟨fun V => ⟨[g,i,o,z,[],[],V,[],[],[],[],[]],[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,o,z,[],[]],[]::[]::[]::[]::[]::U::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩⟩ (x) ([]) (lenx)
  have h7 := clearAt [g,i,o,z,[],[],packetWord (x) ([]),[],[],[],[],[]] (x) ([]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r) (lenx)
  have h8 := fetchAt (i:=6) (j:=4) (F:=fun U V => g::i::o::z::V::[]::U::[]::[]::[]::[]::[]::[]::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r)
    ⟨fun V => ⟨[g,i,o,z,V,[]],[]::[]::[]::[]::[]::[]::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,o,z],[]::U::[]::[]::[]::[]::[]::[]::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r,rfl,fun _ => rfl⟩⟩ (x) ([]) (lenx)
  have h9 := twinOk (i:=27) (j:=7) (F:=fun U V => i::o::z::x::[]::[]::[]::V::[]::[]::[]::[]::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::[]::r)
    ⟨fun V => ⟨[i,o,z,x,[],[],[],V,[],[],[],[],[],[],j,[],[],[],[],[],[],[],[],[],[],[],[]],[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,o,z,x,[],[],[]],[]::[]::[]::[]::[]::[]::j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::[]::r,rfl,fun _ => rfl⟩⟩
    (f) (g) (lenf)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8.next (h9)))))))))
#print axioms LaunchOk
end SatReview.Gen.Hist.VM.Inspect
