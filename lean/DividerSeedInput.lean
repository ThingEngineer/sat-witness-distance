import DividerZeroLoop
namespace SatReview.Gen.Hist.VM.Divider
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def SeedInput := Start.twin 18 20 ;; put 20 true ;; put 21 false
theorem SeedInputOk {d : Nat} (g i z o s m b : Bits) (r : Bank)
    (hm : m.length ≤ d) :
    Good d SeedInput (g::i::[]::[]::z::o::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::s::m::b::[]::[]::r)
      (g::i::[]::[]::z::o::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::s::m::b::(true::m)::(false::[])::r) := by
  have h0 := twinOk (i:=17) (j:=19) (F:=fun U V => i::[]::[]::z::o::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::s::U::b::V::[]::r)
    ⟨fun V => ⟨[i,[],[],z,o,[],[],[],[],[],[],[],[],[],[],[],s],b::V::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,[],[],z,o,[],[],[],[],[],[],[],[],[],[],[],s,U,b],[]::r,rfl,fun _ => rfl⟩⟩
    (m) (g) (hm)
  have h1 := write d [g,i,[],[],z,o,[],[],[],[],[],[],[],[],[],[],[],s,m,b] (m) ([]::r) true
  have h2 := write d [g,i,[],[],z,o,[],[],[],[],[],[],[],[],[],[],[],s,m,b,(true::m)] ([]) (r) false
  exact h0.next (h1.next (h2))
#print axioms SeedInputOk
end SatReview.Gen.Hist.VM.Divider
