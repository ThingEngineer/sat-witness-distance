import CircuitRoom
namespace SatReview.Gen.Hist.VM.Circuit
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem roomStep (es : Entries) (b : Bits) (a : Gate) (g : Bits) :
    (Ledger.tape (Circuit.update es b a).fst).length + g.length ≤
      (Ledger.tape es).length + (Forward.instruction a g).length := by
  cases a with
  | alloc => exact Nat.le_refl _
  | pin => exact Nat.le_refl _
  | logic => exact Nat.le_refl _
  | bridge x z =>
    exact roomAdd es (liftA z) _ _ _ (fieldRoom (args (.bridge x z)) .digit g _ (.inl rfl))
  | maj x y z i t =>
    exact roomAdd es (liftA (aux i)) _ _ _ (fieldRoom (args (.maj x y z i t)) .vote g _ (.inr rfl))
  | raw x y z =>
    have u := fieldRoom (args (.raw x y z)) .row g (liftA z) (.inl rfl)
    dsimp only [Circuit.update]
    unfold Circuit.force
    cases Circuit.read es (liftA x) || Circuit.read es (liftA y)
    · exact roomAdd es (liftA z) z.pos _ _ u
    · exact Nat.add_le_add_left (Nat.le_trans (Nat.le_add_left _ _) u) _
theorem tickCost (a : Gate) (g : Bits) : ticks a + g.length ≤ (Forward.instruction a g).length := by
  rw [Nat.add_comm]
  cases a with
  | alloc => exact Nat.le_refl _
  | pin => exact Nat.le_refl _
  | logic => exact Nat.le_refl _
  | raw x y z => exact Nat.succ_le_succ (Nat.le_trans (Nat.le_succ _)
      (Emit.fieldsFit (args (.raw x y z)) (false::g) (Nat.le_refl _)).right)
  | bridge x z => exact Nat.succ_le_succ (Nat.le_trans (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))
      (Emit.fieldsFit (args (.bridge x z)) (true::false::g) (Nat.le_refl _)).right)
  | maj x y z i t => exact Nat.succ_le_succ (Nat.le_trans (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))
      (Emit.fieldsFit (args (.maj x y z i t)) (true::true::g) (Nat.le_refl _)).right)
#print axioms roomStep
#print axioms tickCost
end SatReview.Gen.Hist.VM.Circuit
