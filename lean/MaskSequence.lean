import MaskBatch
namespace SatReview.Gen.Hist.VM.Mask
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy
def consecutive (js : List Nat) (j : Nat) :=
  ∀ u, u < js.length → js.getD u 0 = j+u

theorem sequenceRange (n : Nat) : consecutive (List.range n) 0 := by
  intro u hu
  have equalMap (xs : List Nat) : xs.map (fun t => t) = xs := by
    induction xs with
    | nil => rfl
    | cons x _ ih => exact congrArg (List.cons x) ih
  rw [rangeSize] at hu
  rw [Nat.zero_add,← equalMap (List.range n)]
  exact rangeGet (fun t => t) 0 n [] u hu

theorem consecutiveTail {j k : Nat} {js : List Nat} (h : consecutive (k::js) j) :
    k = j ∧ consecutive js (j+1) := by
  refine ⟨h 0 (Nat.succ_pos _),?_⟩
  intro u hu
  rw [Nat.add_assoc,Nat.add_comm 1]
  exact h (u+1) (Nat.succ_lt_succ hu)

def columns (a : Data) (js : List Nat) := eachA (column a.r a.xs a.f) js
def records (a : Data) (js : List Nat) := eachLog (columnTrace a.r a.xs a.f) js

theorem recordsStep (a : Data) (j i : Nat) (js : List Nat) :
    let c := column a.r a.xs a.f j i
    let z := columns a (j::js) i
    z.next = (columns a js c.next).next ∧
    z.value = c.value::(columns a js c.next).value ∧
    (records a (j::js) i).gates = (columnTrace a.r a.xs a.f j i).gates ++
      ((records a js c.next).gates ++ []) := ⟨rfl,rfl,rfl⟩
#print axioms sequenceRange
#print axioms consecutiveTail
#print axioms recordsStep
end SatReview.Gen.Hist.VM.Mask
