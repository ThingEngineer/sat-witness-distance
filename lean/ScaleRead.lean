import ScaleShift
namespace SatReview.Gen.Hist.VM.Scale
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def Read := fetch 6 2 ;; wipe 2 ;; put 4 false
theorem ReadOk {d : Nat} (q k j b v y ys : Bits) (r : Bank)
    (hy : y.length ≤ d) :
    Good d Read (q::[]::[]::[]::k::[]::packetWord y ys::j::b::v::r)
      (q::[]::[]::[]::(false::k)::[]::ys::j::b::v::r) := by
  have h0 := fetchAt (i:=6) (j:=2) (F:=fun U V => q::[]::V::[]::k::[]::U::j::b::v::r)
    ⟨fun V => ⟨[q,[],V,[],k,[]],j::b::v::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[q,[]],[]::k::[]::U::j::b::v::r,rfl,fun _ => rfl⟩⟩ (y) (ys) (hy)
  have h1 := clearAt [q,[]] (y) ([]::k::[]::ys::j::b::v::r) (hy)
  have h2 := write d [q,[],[],[]] (k) ([]::ys::j::b::v::r) false
  exact h0.next (h1.next (h2))
#print axioms ReadOk
end SatReview.Gen.Hist.VM.Scale
