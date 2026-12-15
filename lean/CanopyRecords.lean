import CanopyTop
namespace SatReview.Gen.Hist.VM.Canopy
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove
def cols (j i : Nat) (f : Nat → Nat) :=
  eachA (column j (names j i).value f) (List.range j)
def colLog (j i : Nat) (f : Nat → Nat) : Logged (cols j i f) :=
  eachLog (fun _ => treeLog _ _ _) _
def nextRecords (j i : Nat) (data : List Nat) :=
  let n := (selected j i).next
  let u := cols j i (fun k => k) n
  (colLog j i (fun k => k) n).gates ++
    ((colLog j i (fun k => data.getD k 0) u.next).gates ++ [])

theorem selectionSplit (j i : Nat) (data : List Nat) :
    (selectionLog j data i).gates = prefixGates j i ++ nextRecords j i data := by
  rw [prefixGates,prior,catLaw,catLaw]
  rfl

theorem canopyPrice : Forge.price code = ⟨1022,3⟩ := by
  rw [code,seqC,treePhase,seqC,seqC,treePrice,leafCode,seqC,buildCount,seqC,
    mulC,allocateCode,seqC,seqC,seqC,mulC,mulC]
  rfl
#print axioms selectionSplit
#print axioms canopyPrice
end SatReview.Gen.Hist.VM.Canopy
