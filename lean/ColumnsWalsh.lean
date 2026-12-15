import ColumnsAxis
namespace SatReview.Gen.Hist.VM.Columns
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def tableAt (d : Nat) := Walsh.table (Walsh.addressWidth d) d
theorem explicit (xs : Signals) (d i : Nat) (g : Bits) (r : Bank)
    (a : Tile.signed xs) (p : i ≤ g.length) (h : Walsh.addressWidth d = xs.length) :
    Executes machine (source xs (tableAt d) i g r) (axisResult xs (tableAt d) i g r) := by
  rw [sameAxis xs (tableAt d) _ _ _ h]
  exact full xs (tableAt d) i g r a p (rowWidth (Walsh.codeTable (Walsh.addressWidth d) (Walsh.codes (Walsh.addressWidth d) d)) d (Walsh.addressWidth d))
theorem exact (xs : Signals) (d i : Nat) (g : Bits) (r : Bank)
    (a : Tile.signed xs) (p : i ≤ g.length) (h : Walsh.addressWidth d = xs.length)
    (coins : Bits) :
    run (Flow.program machine) (VM.pack (arena (source xs (tableAt d) i g r))) coins =
      (true,VM.pack (arena (axisResult xs (tableAt d) i g r))) :=
  Flow.execute (explicit xs d i g r a p h) coins
#print axioms explicit
#print axioms exact
end SatReview.Gen.Hist.VM.Columns
