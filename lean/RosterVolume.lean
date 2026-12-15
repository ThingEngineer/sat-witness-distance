import RosterEnd
namespace SatReview.Gen.Hist.VM.Roster
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask
theorem tableBound {b : Nat} (ys : List Nat) (h : ∀ y, y ∈ ys → y ≤ b) :
    (Mask.table ys).length ≤ (2*b+2)*ys.length+1 := by
  induction ys with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    have u := ih (fun z hz => h z (List.Mem.tail _ hz))
    have t := Nat.le_trans (binSize y) (h y (List.Mem.head _))
    have fieldEq : (Mask.table (y::ys)).length = (putNumber y (Mask.table ys)).length+1 := rfl
    rw [fieldEq,numberLen,List.length_cons,Nat.mul_succ]
    have a := Nat.succ_le_succ (Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left 2 t)) u)
    rw [Nat.add_comm (2*b+1),Nat.add_assoc ((2*b+2)*ys.length) 1,Nat.add_comm 1] at a
    exact a

theorem rangeBound (k : Nat) : (Mask.table (List.range k)).length ≤ (2*k+2)*k+1 := by
  have auxLoop (m : Nat) (ys : List Nat) (l : m ≤ k) (f : ∀ y, y ∈ ys → y ≤ k) :
      ∀ y, y ∈ List.range.loop m ys → y ≤ k := by
    induction m generalizing ys with
    | zero => exact f
    | succ m ih =>
      apply ih (m::ys) (Nat.le_of_succ_le l)
      intro y h
      cases h with
      | head => exact Nat.le_of_succ_le l
      | tail _ e => exact f y e
  have b := tableBound (b:=k) (List.range k) (auxLoop k [] (Nat.le_refl _) (by intro y h; cases h))
  rw [rangeSize] at b
  exact b
#print axioms tableBound
#print axioms rangeBound
end SatReview.Gen.Hist.VM.Roster
