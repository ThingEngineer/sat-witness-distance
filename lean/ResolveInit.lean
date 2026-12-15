import ResolveNext
namespace SatReview.Gen.Hist.VM.Resolve
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Init := Start.twin 3 6 ;; put 6 true
theorem InitOk {d : Nat} (g i c z w s : Bits) (r : Bank)
    (hz : z.length ≤ d) :
    Good d Init (g::i::c::z::w::[]::[]::[]::s::[]::[]::r)
      (g::i::c::z::w::[]::(true::z)::[]::s::[]::[]::r) := by
  have h0 := twinOk (i:=2) (j:=5) (F:=fun U V => i::c::U::w::[]::V::[]::s::[]::[]::r)
    ⟨fun V => ⟨[i,c],w::[]::V::[]::s::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,c,U,w,[]],[]::s::[]::[]::r,rfl,fun _ => rfl⟩⟩
    (z) (g) (hz)
  have h1 := write d [g,i,c,z,w,[]] (z) ([]::s::[]::[]::r) true
  exact h0.next (h1)
#print axioms InitOk
end SatReview.Gen.Hist.VM.Resolve
