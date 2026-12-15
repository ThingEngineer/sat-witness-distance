import RosterVolume
namespace SatReview.Gen.Hist.VM.Roster
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask
theorem treeUpper (r i : Nat) (xs : Signals) (s : Bool) (l : xs.length = 2^r) :
    (tree r s xs i).next ≤ i+2^r := by
  have t := rootInfo s l (signalRoom xs (Nat.le_add_right _ (K (i+2^r))))
    (Nat.le_add_left _ _)
  exact Nat.le_of_succ_le (Nat.le_of_eq t.right.right)

theorem firstBound (j i : Nat) : firstKey j i ≤ i+2^j+2^j := by
  have t := treeUpper j (names j i).next (names j i).value true (leafNames j i).len
  have l : (names j i).next = i+2^j := (leafNames j i).next
  exact Nat.le_trans t (Nat.le_of_eq (congrArg (fun n => n + 2^j) l))

theorem columnsBound (a : Mask.Data) (l : a.xs.length = 2^a.r) (i : Nat) (js : List Nat) :
    (columns a js i).next ≤ i + 2^a.r * js.length := by
  induction js generalizing i with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    have m := maskSafe a.xs a.f j 0 (signalRoom a.xs (Nat.le_refl _))
    have b := treeUpper a.r i _ false (m.right.trans l)
    let v := (column a.r a.xs a.f j i).next
    have k : v ≤ i+2^a.r := b
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2^a.r*js.length),← Nat.add_assoc]
    exact Nat.le_trans (ih v) (Nat.add_le_add_right k _)

theorem secondBound (j i : Nat) : secondKey j i ≤ firstKey j i+2^j*j := by
  have t := columnsBound (Mask.addresses j i) (leafNames j i).len (firstKey j i) (List.range j)
  rw [rangeSize] at t
  exact t
#print axioms treeUpper
#print axioms firstBound
#print axioms columnsBound
#print axioms secondBound
end SatReview.Gen.Hist.VM.Roster
