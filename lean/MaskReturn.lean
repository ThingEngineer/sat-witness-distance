import MaskSigned
namespace SatReview.Gen.Hist.VM.Mask
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy
theorem signedWalk {d : Nat} (xs : Signals) (h : small d xs)
    (i : Nat) (g u m : Bits) (r : Bank) :
    Forge.Walk d 8 reverseItem xs.length
      (station g i u (Grove.stream xs []) ++ (m::markers xs.length [false]::r))
      (station g i (Grove.stream xs.reverse u) [] ++ (markers xs.length m::[false]::r)) := by
  induction xs generalizing u m with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons x xs ih =>
    have a := signedBack x h.left i g u (Grove.stream xs []) m (markers xs.length [false]) r
    have z := a.append (ih h.right (signal x u) (true::m))
    rw [Nat.add_comm 1,markersSucc] at z
    rw [revSignal,streamJoin]
    exact z


#print axioms signedWalk
end SatReview.Gen.Hist.VM.Mask
