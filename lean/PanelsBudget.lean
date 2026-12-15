import PanelsLoop
namespace SatReview.Gen.Hist.VM.Panels
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {b : Gen.Block} {xs : Signals} {i c s : Nat} {g y u : Bits} {r : Bank}
def fee := applyBudget (Forge.price Panels.code) spaceCost
def cost (q : Chance) (m : Program) := applyBudget fee.clock (Replay.envelope q m)
def device (q : Chance) (m : Program) : Flow.Piece :=
  ⟨Panels.code.code,(cost q m).clock⟩
theorem cover (p : i ≤ g.length)
    (t : (outputBits (Panels.done b xs i c).value (printed b xs i c g)).length ≤ s) :
    Cover b xs i c g y [false] r (Flow.mass (Panels.start b xs i c g y [false] r)+s) := by
  have a := outputBounds (Panels.done b xs i c).value (printed b xs i c g)
  refine ⟨p,?_,?_,?_,?_,?_,?_,?_,Nat.le_trans (Nat.le_trans a.right.left t)
    (Nat.le_add_left _ _),?_⟩
  · apply Nat.le_trans _ (Nat.le_add_right _ _)
    apply Flow.field
    exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  · apply Nat.le_trans _ (Nat.le_add_right _ _)
    apply Flow.field
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  · apply Nat.le_trans _ (Nat.le_add_right _ _)
    apply Flow.field
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  · apply Nat.le_trans _ (Nat.le_add_right _ _)
    apply Flow.field
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  · apply Nat.le_trans _ (Nat.le_add_right _ _)
    apply Flow.field
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
  · apply Nat.le_trans _ (Nat.le_add_right _ _)
    apply Flow.field
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
  · exact Nat.le_trans (packedTail (arena (Panels.start b xs i c g y [false] [])) r)
      (Nat.le_add_right _ _)
  · rw [written,sameSize]
    exact Nat.le_trans (Nat.le_trans (strip _ _) t) (Nat.le_add_left _ _)
theorem runDevice (q : Chance) (m : Program) (p : Columns.rectangular b) (a : Tile.signed xs)
    (l : xs.length = (b.width+b.width)*c) (j : i ≤ g.length)
    (t : (outputBits (Panels.done b xs i c).value (printed b xs i c g)).length ≤
      18*(sourceFee q m).clock.bound (Flow.mass (Panels.start b xs i c g y [false] r))+1) :
    Executes (device q m) (Panels.start b xs i c g y [false] r)
      (ended b xs i c g y [false] r) := by
  let z := Flow.mass (Panels.start b xs i c g y [false] r)
  let u := z+(18*(sourceFee q m).clock.bound z+1)
  exact (generate p a l (cover j t)).sound.grow
    (Nat.le_trans (Panels.code.paid.covers (space u))
      (Nat.le_trans (fee.covers u) ((cost q m).covers z)))
#print axioms cover
#print axioms runDevice
end SatReview.Gen.Hist.VM.Panels
