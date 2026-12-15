import MatrixSize
namespace SatReview.Gen.Hist.VM.Matrix
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {xs ys : Signals} {rs : RowsB} {i s : Nat} {g : Bits} {r : Bank}
def finalPanel (xs ys : Signals) (rs : RowsB) (i : Nat) (g : Bits) :=
  panel (finish xs ys rs i g) (allRows xs ys rs i).next xs ys
theorem walk (a : Tile.signed xs) (b : Tile.signed ys) (v : Matrix.valid ys rs)
    (h : Matrix.Fits xs ys rs i g r s) :
    Forge.Walk (space s) 10 Matrix.unit rs.length (Matrix.begin g i xs ys rs r)
      (finalPanel xs ys rs i g ++ ([false]::r)) := by
  induction rs generalizing i g with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons p rs ih =>
    have t := stageOk g i xs ys p (stream xs.length rs) r a b h.index (v p (.head _))
    have w : Good (space s) Matrix.unit (desk g i xs ys (cellBits xs.length p (stream xs.length rs)) r)
        (Matrix.begin (MatchRow.written xs ys p.fst p.snd i g) (part xs ys p i).next xs ys rs r) :=
      ⟨Runs.grow t (monotoneClock stage.clock (paid h))⟩
    have l := once (panel g i xs ys) (cellBits xs.length p (stream xs.length rs)) r w
    have m := l.append (ih (fun y hy => v y (.tail _ hy)) (smaller h))
    rw [Nat.add_comm 1] at m
    rw [finalPanel,step]
    exact m
theorem generate (a : Tile.signed xs) (b : Tile.signed ys) (v : Matrix.valid ys rs)
    (h : Matrix.Fits xs ys rs i g r s) :
    Good (space s) Matrix.code (Matrix.begin g i xs ys rs r)
      (finalPanel xs ys rs i g ++ ([]::r)) :=
  Forge.Walk.exit (finalPanel xs ys rs i g) [] r (walk a b v h)
    (Nat.le_trans (minimum _ _) (Nat.le_trans h.rows (Nat.le_add_left _ _)))
#print axioms walk
#print axioms generate
end SatReview.Gen.Hist.VM.Matrix
