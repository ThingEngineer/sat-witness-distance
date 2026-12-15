import QueryPrepared
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
-- Addition of two charged programs takes the larger exponent.
theorem jointly {f g : Nat → Nat} (a : Budget f) (b : Budget g) (s : Nat) :
    f s + g s ≤ (Clock.mk (a.clock.factor+b.clock.factor)
      (Nat.max a.clock.power b.clock.power)).bound s :=
  atPlus (atDegree (Nat.succ_pos s) (a.covers s) (maxBoth _ b.clock.power).left)
    (atDegree (Nat.succ_pos s) (b.covers s) (maxBoth a.clock.power _).right)

def together {f g : Nat → Nat} (a : Budget f) (b : Budget g) :
    Budget (fun s => f s+g s) :=
  ⟨⟨a.clock.factor+b.clock.factor,Nat.max a.clock.power b.clock.power⟩,jointly a b⟩
#print axioms jointly
end SatReview.Gen.Hist.VM.Forge
