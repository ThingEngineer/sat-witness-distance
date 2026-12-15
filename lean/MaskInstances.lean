import MaskMachine
namespace SatReview.Gen.Hist.VM.Mask
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy
theorem allocatedPositive (j i : Nat) : Every Grove.positive (names j i).value :=
  (Canopy.leafSigns (i:=i) (List.range (2^j)) (Nat.le_refl _)).left

theorem addressValid (j i : Nat) : Valid (addresses j i) := by
  have len : (names j i).value.length = 2^j := (leafNames j i).len
  have bound : (List.range (2^j)).length = (names j i).value.length :=
    (rangeSize _).trans len.symm
  refine ⟨allocatedPositive j i,len,Nat.le_of_eq bound,?_⟩
  intro u h
  have p := sequenceRange (2^j) u (Nat.lt_of_lt_of_le h (Nat.le_of_eq bound.symm))
  rw [Nat.zero_add] at p
  exact p

theorem dataValid {j : Nat} {m : MapData} (h : Hist.Table j m) (i : Nat) :
    Valid (values j i m.kept) :=
  ⟨allocatedPositive j i,(leafNames j i).len,
    Nat.le_trans h.size (Nat.le_of_eq (leafNames j i).len.symm),fun _ _ => rfl⟩

theorem connected {j : Nat} {m : MapData} (h : Hist.Table j m) (i : Nat) :
    Valid (addresses j i) ∧ Valid (values j i m.kept) ∧
    (selectionLog j m.kept i).gates = prefixGates j i ++ nextRecords j i m.kept :=
  ⟨addressValid j i,dataValid h i,agree j i m.kept⟩
#print axioms allocatedPositive
#print axioms addressValid
#print axioms dataValid
#print axioms connected
end SatReview.Gen.Hist.VM.Mask
