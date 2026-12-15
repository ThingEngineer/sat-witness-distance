import MatrixTotal
namespace SatReview.Gen.Hist.VM.Matrix
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def memory : Budget (fun s => space (maximum s)) :=
  let b := applyBudget spaceCost.clock fullCost
  ⟨b.clock,fun s => Nat.le_trans (spaceCost.covers _) (b.covers s)⟩
def machine : Piece := ⟨Matrix.code.code,(applyBudget (Forge.price Matrix.code) memory).clock⟩
variable {xs ys : Signals} {rs : RowsB} {i : Nat} {g : Bits}
theorem generated (x : Tile.signed xs) (y : Tile.signed ys) (v : Matrix.valid ys rs)
    (p : i ≤ g.length) (r : Bank) :
    Executes machine (Matrix.begin g i xs ys rs r) (finalPanel xs ys rs i g ++ ([]::r)) := by
  let s := Flow.mass (Matrix.begin g i xs ys rs r)
  have h := generate x y v (covered (r:=r) x y v p)
  exact h.sound.grow (Nat.le_trans (Matrix.code.paid.covers (space (maximum s)))
    ((applyBudget (Forge.price Matrix.code) memory).covers s))
theorem exact (x : Tile.signed xs) (y : Tile.signed ys) (v : Matrix.valid ys rs)
    (p : i ≤ g.length) (r : Bank) (coins : Bits) :
    run (Flow.program machine) (VM.pack (arena (Matrix.begin g i xs ys rs r))) coins =
      (true,VM.pack (arena (finalPanel xs ys rs i g ++ ([]::r)))) :=
  Flow.execute (generated x y v p r) coins
#print axioms generated
#print axioms exact
end SatReview.Gen.Hist.VM.Matrix
