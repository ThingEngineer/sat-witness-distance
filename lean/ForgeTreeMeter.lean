import ForgeWordMeter
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
theorem coupleM (s : Bool) (a b : Aux) : Meter (couple s a b) := by
  cases s
  · exact fun i => Nat.add_le_add_left (show 1 ≤ 7 by decide) i
  · exact fun i => Nat.add_le_add_left (show 1 ≤ 9 by decide) i

theorem levelM (s : Bool) : ∀ xs, Meter (level s xs)
  | [] => unitM _
  | [_] => unitM _
  | a::b::xs => seqM (coupleM s a b) (fun _ => seqM (levelM s xs) (fun _ => unitM _))

theorem treeM (r : Nat) (s : Bool) (xs : Signals) : Meter (tree r s xs) := by
  unfold tree
  apply seqM
  · apply resetM
    apply stepM
    exact fun _ => levelM s
  · exact fun _ => unitM _

theorem selectionM (r : Nat) (data : List Nat) : Meter (selection r data) := by
  have col (xs : Signals) (f : Nat → Nat) (j : Nat) : Meter (column r xs f j) := treeM _ _ _
  unfold selection
  apply seqM
  · exact eachM (fun _ => specialM) _
  intro xs
  apply seqM (treeM r true xs)
  intro u
  apply seqM (emitM _ _ _)
  intro _
  apply seqM (emitM _ _ _)
  intro _
  apply seqM (eachM (col _ _) _)
  intro _
  exact seqM (eachM (col _ _) _) (fun _ => unitM _)
#print axioms coupleM
#print axioms levelM
#print axioms treeM
#print axioms selectionM
end SatReview.Gen.Hist.VM.Forge
