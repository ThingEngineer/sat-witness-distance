import ReplayReverse
namespace SatReview.Gen.Hist.VM.Replay
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def DuplicateCode := Start.twin 10 14
def Duplicate : Flow.Piece := ⟨DuplicateCode.code,Forge.price DuplicateCode⟩
def DuplicateInput (g i z o t a : Bits) (r : Bank) :=
  g::i::[]::[]::z::o::[]::[]::[]::[]::t::a::[]::[]::[]::r
theorem DuplicateOk (g i z o t a : Bits) (r : Bank) :
    Executes Duplicate (DuplicateInput g i z o t a r)
      (g::i::[]::[]::z::o::[]::[]::[]::[]::t::a::[]::[]::t::r) := by
  let bank0 := DuplicateInput g i z o t a r
  let d := Flow.mass bank0
  have lent : t.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=DuplicateCode)
  have h0 := twinOk (i:=9) (j:=13) (F:=fun U V => i::[]::[]::z::o::[]::[]::[]::[]::U::a::[]::[]::V::r)
    ⟨fun V => ⟨[i,[],[],z,o,[],[],[],[]],a::[]::[]::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,[],[],z,o,[],[],[],[],U,a,[],[]],r,rfl,fun _ => rfl⟩⟩
    (t) (g) (lent)
  exact h0
#print axioms DuplicateOk
end SatReview.Gen.Hist.VM.Replay
