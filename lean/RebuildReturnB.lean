import RebuildReturnA
namespace SatReview.Gen.Hist.VM.Rebuild
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def ReturnBCode := spill 25 2 ;; wipe 25 ;; fetch 2 18 ;; spill 27 2 ;; wipe 27 ;; fetch 2 7
def ReturnB : Flow.Piece := ⟨ReturnBCode.code,Forge.price ReturnBCode⟩
def ReturnBInput (g i z o x m j : Bits) (r : Bank) :=
  []::[]::[]::[]::[]::[]::[]::[]::[]::[]::g::i::z::o::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r
theorem ReturnBOk (g i z o x m j : Bits) (r : Bank) :
    Executes ReturnB (ReturnBInput g i z o x m j r)
      ([]::[]::[]::[]::[]::[]::[]::j::[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::r) := by
  let bank0 := ReturnBInput g i z o x m j r
  let d := Flow.mass bank0
  have lenm : m.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenj : j.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=ReturnBCode)
  have h0 := saveAt (i:=25) (j:=2) (F:=fun U V => []::[]::V::[]::[]::[]::[]::[]::[]::[]::g::i::z::o::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::U::[]::j::r)
    ⟨fun V => ⟨[[],[],V,[],[],[],[],[],[],[],g,i,z,o,[],[],[],x,[],[],[],[],[],[],[]],[]::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::[]::[]::[]::[]::[]::g::i::z::o::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::U::[]::j::r,rfl,fun _ => rfl⟩⟩ (m) ([]) (lenm)
  have h1 := clearAt [[],[],packetWord (m) ([]),[],[],[],[],[],[],[],g,i,z,o,[],[],[],x,[],[],[],[],[],[],[]] (m) ([]::j::r) (lenm)
  have h2 := fetchAt (i:=2) (j:=18) (F:=fun U V => []::[]::U::[]::[]::[]::[]::[]::[]::[]::g::i::z::o::[]::[]::[]::x::V::[]::[]::[]::[]::[]::[]::[]::[]::j::r)
    ⟨fun V => ⟨[[],[]],[]::[]::[]::[]::[]::[]::[]::g::i::z::o::[]::[]::[]::x::V::[]::[]::[]::[]::[]::[]::[]::[]::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],[],[],[],[],[],[],g,i,z,o,[],[],[],x],[]::[]::[]::[]::[]::[]::[]::[]::j::r,rfl,fun _ => rfl⟩⟩ (m) ([]) (lenm)
  have h3 := saveAt (i:=27) (j:=2) (F:=fun U V => []::[]::V::[]::[]::[]::[]::[]::[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::U::r)
    ⟨fun V => ⟨[[],[],V,[],[],[],[],[],[],[],g,i,z,o,[],[],[],x,m,[],[],[],[],[],[],[],[]],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::[]::[]::[]::[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::U::r,rfl,fun _ => rfl⟩⟩ (j) ([]) (lenj)
  have h4 := clearAt [[],[],packetWord (j) ([]),[],[],[],[],[],[],[],g,i,z,o,[],[],[],x,m,[],[],[],[],[],[],[],[]] (j) (r) (lenj)
  have h5 := fetchAt (i:=2) (j:=7) (F:=fun U V => []::[]::U::[]::[]::[]::[]::V::[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[[],[]],[]::[]::[]::[]::V::[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],[],[],[]],[]::[]::g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (j) ([]) (lenj)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5)))))
#print axioms ReturnBOk
end SatReview.Gen.Hist.VM.Rebuild
