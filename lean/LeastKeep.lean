import LeastSpec
namespace SatReview.Gen.Hist.VM.Least
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Keep := wipe 14 ;; Start.twin 7 14
theorem KeepOk {d : Nat} (x m s u : Bits) (r : Bank)
    (p : x.length ≤ d) (q : u.length ≤ d) :
    Good d Keep ([]::[]::[]::[]::[]::[]::[]::x::[]::[]::[]::[]::m::s::u::r)
      ([]::[]::[]::[]::[]::[]::[]::x::[]::[]::[]::[]::m::s::x::r) := by
  have h0 := clearAt [[],[],[],[],[],[],[],x,[],[],[],[],m,s] (u) (r) (q)
  have h1 := twinOk (i:=6) (j:=13) (F:=fun U V => []::[]::[]::[]::[]::[]::U::[]::[]::[]::[]::m::s::V::r)
    ⟨fun V => ⟨[[],[],[],[],[],[]],[]::[]::[]::[]::m::s::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[],[],[],[],U,[],[],[],[],m,s],r,rfl,fun _ => rfl⟩⟩
    (x) ([]) (p)
  exact h0.next (h1)
#print axioms KeepOk
end SatReview.Gen.Hist.VM.Least
