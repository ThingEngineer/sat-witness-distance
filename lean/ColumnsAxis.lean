import ColumnsTable
namespace SatReview.Gen.Hist.VM.Columns
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem rowWidth (X : SignTable) (d k : Nat) : rectangular (tabulate X d k) := by
  have h := (tabulated X d k).right.left
  have all (ts : List Nat) (j : Nat) :
      ∀ p, p ∈ List.enumFrom j (ts.map (fun t => (List.range d).map (fun i => X i t))) →
        p.snd.length = d := by
    induction ts generalizing j with
    | nil => intro p l; cases l
    | cons t ts ih =>
      intro p l
      cases l with
      | head => exact mapRangeSize _ _
      | tail _ w => exact ih (j+1) _ w
  intro p l
  exact (all (List.range (2^k)) 0 p l).trans h.symm
theorem takeAll (xs : Signals) : xs.take xs.length = xs := by
  induction xs with
  | nil => rfl
  | cons x _ ih => exact congrArg (List.cons x) ih
def axisResult (xs : Signals) (b : Gen.Block) (i : Nat) (g : Bits) (r : Bank) :=
  let t := axisRun xs [b] i
  Matrix.desk (tape (axisLog xs [b] i).gates g) t.next xs t.value [] r
theorem sameAxis (xs : Signals) (b : Gen.Block) (i : Nat) (g : Bits) (r : Bank)
    (h : b.width = xs.length) : axisResult xs b i g r = result xs b i g r := by
  have t : (axisLog xs [b] i).gates = (fixedLog (xs.take b.width) b i).gates ++ [] := rfl
  have v : (axisRun xs [b] i).value = (fixedTable (xs.take b.width) b i).value := rfl
  have u : (axisRun xs [b] i).next = (fixedTable (xs.take b.width) b i).next := rfl
  dsimp only [axisResult]
  rw [t,v,u,Tile.emptyRight,h,takeAll]
  rfl
#print axioms rowWidth
#print axioms takeAll
#print axioms sameAxis
end SatReview.Gen.Hist.VM.Columns
