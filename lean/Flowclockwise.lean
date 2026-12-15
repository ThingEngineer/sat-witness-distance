import FlowInput
namespace SatReview.Gen.Hist.VM.Flow
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def clockwiseCode := Start.twin 18 14 ;; put 14 true ;; wipe 19
def clockwise : Piece := ⟨clockwiseCode.code,Forge.price clockwiseCode⟩
def clockwiseInput (g i z o s q m b : Bits) (r : Bank) :=
  g::i::[]::[]::z::o::[]::[]::[]::[]::[]::s::[]::[]::[]::[]::q::[]::m::b::[]::[]::r
theorem clockwiseOk (g i z o s q m b : Bits) (r : Bank) :
    Executes clockwise (clockwiseInput g i z o s q m b r)
      (g::i::[]::[]::z::o::[]::[]::[]::[]::[]::s::[]::[]::(true::m)::[]::q::[]::m::[]::[]::[]::r) := by
  let bank0 := clockwiseInput g i z o s q m b r
  let d := mass bank0
  have lenm : m.length ≤ d := by
    apply field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenb : b.length ≤ d := by
    apply field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply charge (p:=clockwiseCode)
  have h0 := twinOk (i:=17) (j:=13) (F:=fun U V => i::[]::[]::z::o::[]::[]::[]::[]::[]::s::[]::[]::V::[]::q::[]::U::b::[]::[]::r)
    ⟨fun V => ⟨[i,[],[],z,o,[],[],[],[],[],s,[],[],V,[],q,[]],b::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,[],[],z,o,[],[],[],[],[],s,[],[]],[]::q::[]::U::b::[]::[]::r,rfl,fun _ => rfl⟩⟩
    (m) (g) (lenm)
  have h1 := write d [g,i,[],[],z,o,[],[],[],[],[],s,[],[]] (m) ([]::q::[]::m::b::[]::[]::r) true
  have h2 := clearAt [g,i,[],[],z,o,[],[],[],[],[],s,[],[],(true::m),[],q,[],m] (b) ([]::[]::r) (lenb)
  exact h0.next (h1.next (h2))
#print axioms clockwiseOk
end SatReview.Gen.Hist.VM.Flow
