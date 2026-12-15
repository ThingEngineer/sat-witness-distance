import ResolveDevice
namespace SatReview.Gen.Hist.VM.Resolve
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {n : Nat} {a : Request n} {g : Bits}
theorem sourceMeaning (h : Legal a g) (b : Env) (pins : Pins a.p b) :
    valid b (Emit.expand (records a)) ↔ valid b (checked a).rows ∧
      eval (asBit (unsigned b a.xs)) a.f = true := by
  have eqn : Emit.expand (logAll a) = (checked a).rows := (checkLog _ _ _ _).agrees
  rw [records,expandJoin,eqn]
  apply Iff.trans (joinValid _ _ _)
  have e : valid b (Emit.expand [.pin (checked a).value]) ↔
      readW b (checked a).value = true := by
    rw [Emit.expand]
    apply Iff.trans (joinValid _ _ _)
    exact Iff.intro (fun v => (pinTruth b _ 0).mp v.left)
      (fun v => ⟨(pinTruth b _ 0).mpr v,True.intro⟩)
  constructor
  · intro v
    exact ⟨v.left,(checkValue a.f h.width h.size pins a.i v.left).symm.trans (e.mp v.right)⟩
  · intro v
    exact ⟨v.left,e.mpr ((checkValue a.f h.width h.size pins a.i v.left).trans v.right)⟩

theorem priceExact : Forge.price code = ⟨572,3⟩ := by
  rw [code,seqC,seqC,mulC,mulC,stepCode,seqC,scan,write3]
  repeat rw [seqC]
  rfl
#print axioms sourceMeaning
#print axioms priceExact
end SatReview.Gen.Hist.VM.Resolve
