import FlowCost
namespace SatReview.Gen.Hist.VM.Flow
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
theorem field {x : Bank} {b : Bits} (h : b ∈ x) : b.length ≤ mass x :=
  Nat.le_trans (Bypass.component h) (packedTail [[],[],[],[]] _)

theorem charge {x y : Bank} {p : Forge.Block} (h : Good (mass x) p x y) :
    Executes ⟨p.code,Forge.price p⟩ x y :=
  h.sound.grow (p.paid.covers _)

def scale : Piece := ⟨Scale.scaleCode.code,Scale.scaleFee.clock⟩
theorem scaleRuns (q j : Nat) (ys : List Nat) (r : Bank) :
    Executes scale (Scale.initial q j ys r) (Scale.output q j ys r) :=
  (Scale.within q j ys r).sound.grow
    (Nat.le_trans (Scale.scaleCode.paid.covers (Scale.mass q j ys r+Scale.mass q j ys r))
      (Scale.scaleFee.covers (Scale.mass q j ys r)))

def divideP : Piece := ⟨Divider.divideCode.code,Divider.dividerFee.clock⟩
theorem divRuns {a : Divider.Plan} {g : Bits} (h : Divider.Framed a g) (r : Bank) :
    Executes divideP (Divider.inletD a g r) (Divider.endD a g r) := Divider.registerExact h r
#print axioms field
#print axioms charge
#print axioms scaleRuns
#print axioms divRuns
end SatReview.Gen.Hist.VM.Flow
