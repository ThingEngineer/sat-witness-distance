import BroadCompact
namespace SatReview.Gen.Hist.VM.Fitted
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def table (b : Gen.Block) (n : Nat) :=
  tabulate (parallelRows (blockEntry b) n) (blockWidth b) b.width
theorem rectangular {s L : Nat} (p : 20 ≤ s) (l : L ≤ s) :
    ∃ b : Gen.Block, SizedBlock b s L ∧ Columns.rectangular b := by
  cases sizedBlock p l with
  | intro a h =>
    cases h.left.passed.right with
    | intro n x =>
      have t := tabulated (parallelRows (blockEntry a) n) (blockWidth a) a.width
      exact ⟨table a n,⟨testedTable h.left.passed.left x.left x.right.right,
        t.left,t.right.left.trans h.left.cols,h.left.width⟩,Columns.rowWidth _ _ _⟩
#print axioms rectangular
end SatReview.Gen.Hist.VM.Fitted
