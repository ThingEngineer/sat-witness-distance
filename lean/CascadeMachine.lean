import CascadeRun
namespace SatReview.Gen.Hist.VM.Cascade
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {b : Gen.Block} {xs : Signals} {i n j D : Nat} {g s : Bits} {r : Bank}
def fee := applyBudget (Forge.price Cascade.code) volumeFee
def machine (c : Clock) : Piece :=
  ⟨Cascade.code.code,(applyBudget fee.clock (together Budget.size (accounts c))).clock⟩
theorem exact (c : Clock) (p : i ≤ g.length) (l : b.width*(n+1) ≤ xs.length)
    (w : Columns.rectangular b) (a : Tile.signed xs)
    (t : (Cascade.print b xs i n g).length ≤ c.bound (Flow.mass (Cascade.initial b xs i n g r))) :
    Executes (machine c) (Cascade.initial b xs i n g r) (Cascade.output b xs i n g r) := by
  let k := Flow.mass (Cascade.initial b xs i n g r)
  have z := generated (r:=r) (cover p t) l w a
  have u := Nat.le_trans (Cascade.code.paid.covers _) (fee.covers (k+c.bound k))
  exact z.sound.grow (Nat.le_trans u ((applyBudget fee.clock (together Budget.size (accounts c))).covers k))
#print axioms exact
end SatReview.Gen.Hist.VM.Cascade
