import MaskColumns
namespace SatReview.Gen.Hist.VM.Mask
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy
def batchCode := each 17 go
def resultBatch (a : Data) (g : Bits) (i : Nat) (v : Bits) :=
  let z := columns a (List.range a.r) i
  phase a (tape (records a (List.range a.r) i).gates g) z.next a.r
    (Grove.stream z.value.reverse v)

theorem batchOk {a : Data} {d i : Nat} (h : Safe a d)
    (hi : K (i+2^a.r*a.r) ≤ d) (g v : Bits) (r : Bank) :
    Good d batchCode (phase a g i 0 v ++ (markers a.r [false]::r))
      (resultBatch a g i v ++ ([]::r)) := by
  have t := walkColumns (i:=i) h (List.range a.r) (sequenceRange a.r)
    (by rw [rangeSize,Nat.zero_add]) (by rw [rangeSize]; exact hi) g v [false] r
  rw [rangeSize] at t
  exact Forge.Walk.exit (resultBatch a g i v) [] r t (Nat.le_of_succ_le h.height)

def addresses (j i : Nat) : Data :=
  ⟨j,(names j i).value,List.range (2^j),fun k => k⟩
def values (j i : Nat) (data : List Nat) : Data :=
  ⟨j,(names j i).value,data,fun k => data.getD k 0⟩

theorem agree (j i : Nat) (data : List Nat) :
    let n := (Canopy.selected j i).next
    let x := addresses j i
    let y := values j i data
    let u := columns x (List.range j) n
    (selectionLog j data i).gates = prefixGates j i ++
      ((records x (List.range j) n).gates ++ ((records y (List.range j) u.next).gates ++ [])) := by
  exact selectionSplit j i data
#print axioms batchOk
#print axioms agree
end SatReview.Gen.Hist.VM.Mask
