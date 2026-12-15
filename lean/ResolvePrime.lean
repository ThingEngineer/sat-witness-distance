import ResolveSkip
namespace SatReview.Gen.Hist.VM.Resolve
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Prime := wipe 6 ;; Start.twin 4 5
theorem PrimeOk {d : Nat} (g i c z w u s : Bits) (r : Bank)
    (hu : u.length ≤ d) (hw : w.length ≤ d) :
    Good d Prime (g::i::c::z::w::[]::u::[]::s::r)
      (g::i::c::z::w::w::[]::[]::s::r) := by
  have h0 := clearAt [g,i,c,z,w,[]] (u) ([]::s::r) (hu)
  have h1 := twinOk (i:=3) (j:=4) (F:=fun U V => i::c::z::U::V::[]::[]::s::r)
    ⟨fun V => ⟨[i,c,z],V::[]::[]::s::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,c,z,U],[]::[]::s::r,rfl,fun _ => rfl⟩⟩
    (w) (g) (hw)
  exact h0.next (h1)
#print axioms PrimeOk
end SatReview.Gen.Hist.VM.Resolve
