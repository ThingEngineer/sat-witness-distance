import ForgeMeter
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
theorem labelM : Meter label := fun _ => Nat.le_refl _
theorem specialM : Meter special := fun _ => Nat.le_refl _
theorem forceM (x : Wire) : Meter (force x) := fun i => Nat.le_add_right i _
theorem linkM (x : Wire) (a : Aux) : Meter (Gen.link x a) := fun i => Nat.le_add_right i _
theorem emitM (x y z : Aux) : Meter (emitA x y z) := fun i => Nat.le_add_right i _
theorem convertM (x : Wire) : Meter (convert x) :=
  fun i => Nat.add_le_add_left (show 1 ≤ 5 by decide) i
theorem dataM (x : Aux) : Meter (dataBit x) :=
  fun i => Nat.add_le_add_left (show 1 ≤ 5 by decide) i
theorem majM (x y z : Aux) (t : Bool) : Meter (majority x y z t) := by
  cases t
  · exact fun i => Nat.add_le_add_left (show 1 ≤ 7 by decide) i
  · exact fun i => Nat.add_le_add_left (show 1 ≤ 6 by decide) i
theorem allocM (n : Nat) : Meter (allocate n) := by
  unfold allocate
  apply resetM
  apply seqM
  · apply stepM
    exact fun _ _ => seqM labelM (fun _ => unitM _)
  · exact fun _ => seqM labelM (fun _ => seqM labelM (fun _ => unitM _))
#print axioms labelM
#print axioms specialM
#print axioms forceM
#print axioms linkM
#print axioms emitM
#print axioms convertM
#print axioms dataM
#print axioms majM
#print axioms allocM
end SatReview.Gen.Hist.VM.Forge
