import EvenScore
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {x y : Axis} {p i j : Nat}

theorem takeAt (xs : Signals) (h : j < p) :
    (xs.take p).getD j root = xs.getD j root := by
  induction p generalizing xs j with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ p ih =>
    cases xs with
    | nil => cases j <;> rfl
    | cons x xs =>
      cases j with
      | zero => rfl
      | succ j => exact ih xs (Nat.lt_of_succ_lt_succ h)

theorem dropAt (xs : Signals) (p j : Nat) :
    (xs.drop p).getD j root = xs.getD (p+j) root := by
  induction p generalizing xs with
  | zero => rw [Nat.zero_add]; rfl
  | succ p ih =>
    rw [Nat.succ_add]
    cases xs with
    | nil => cases j <;> rfl
    | cons _ xs => exact ih xs

theorem busSize (d : Input) : (addressBus d).length = d.r-1 :=
  conversionLength _ _ _

theorem pairSpace (o : LayoutOK d) (e : d.axes = [(x,y)]) :
    (completeAxis x ∧ completeAxis y) ∧ bitsUsed x + bitsUsed y ≤ d.r-1 := by
  have h := o.axis
  rw [e] at h
  exact ⟨h.tables.left,h.space⟩

theorem busStart (d : Input) : (converted d).next = cutoff d+(d.r-1) :=
  (conversionIndex _ _ _).left

theorem busPos (d : Input) : 0 < (converted d).next := by
  rw [busStart]
  exact Nat.lt_of_lt_of_le (rankScope d).right (Nat.le_add_right _ _)

theorem firstGrows (d : Input) (x : Axis) : (converted d).next ≤ (firstAxis d x).next :=
  (axisScope (available (busPos d) false)
    (taking (reversed (conversionDet (rankScope d).right (rankScope d).left (d.r-1)).run.out)
      (bitsUsed x)) x).grows

theorem busMatch (o : LayoutOK d) (s t lo len : Nat)
    (size : lo+len ≤ d.r-1)
    (same : ∀ j, j < len → digit s (lo+j) = digit t (lo+j)) :
    InScope (equalAt (evenScore d s) (evenScore d t)) (converted d).next
      (((addressBus d).drop lo).take len) := by
  have l : lo+len ≤ (addressBus d).length := by rw [busSize]; exact size
  apply everyOfIndex _ root
  intro j hj
  rw [takeLen _ _ (dropEnough _ l)] at hj
  have lt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj lo) size
  have h : (addressBus d).getD (lo+j) root = aux (cutoff d+(lo+j)) :=
    (conversionIndex _ _ _).right _ lt
  rw [takeAt _ hj,dropAt,h,busStart]
  refine ⟨Nat.add_lt_add_left lt _,?_⟩
  have q : evenScore d s (cutoff d+(lo+j)) = evenScore d t (cutoff d+(lo+j)) := by
    rw [evenConverted o _ _ lt,evenConverted o _ _ lt,same j hj]
  exact q

#print axioms takeAt
#print axioms dropAt
#print axioms busSize
#print axioms pairSpace
#print axioms busStart
#print axioms busPos
#print axioms firstGrows
#print axioms busMatch
end SatReview.Gen.Hist
