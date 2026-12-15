import GrovePositive
namespace SatReview.Gen.Hist.VM.Grove
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
theorem backWalk {d : Nat} (xs : Signals) (p : Every positive xs) (h : small d xs)
    (i : Nat) (g u m : Bits) (r : Bank) :
    Forge.Walk d 8 sendBack xs.length
      (station g i u (stream xs []) ++ (m::markers xs.length [false]::r))
      (station g i (stream xs.reverse u) [] ++ (markers xs.length m::[false]::r)) := by
  induction xs generalizing u m with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons x xs ih =>
    have a := backOne x p.left h.left i g u (stream xs []) m (markers xs.length [false]) r
    have z := a.append (ih p.right h.right (signal x u) (true::m))
    rw [Nat.add_comm 1,markersSucc] at z
    rw [revSignal,streamJoin]
    exact z

theorem reversedTwice (xs : Signals) : xs.reverse.reverse = xs := by
  have auxLoop (as bs cs : Signals) :
      List.reverseAux (List.reverseAux as bs) cs = List.reverseAux bs (as++cs) := by
    induction as generalizing bs with
    | nil => rfl
    | cons x _ ih => exact ih (x::bs)
  have emp : xs ++ [] = xs := by
    induction xs with
    | nil => rfl
    | cons x _ ih => exact congrArg (List.cons x) ih
  exact (auxLoop xs [] []).trans emp

theorem reverseSize (xs : Signals) : xs.reverse.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [revSignal,lenCat,ih]; rfl
#print axioms backWalk
#print axioms reversedTwice
#print axioms reverseSize
end SatReview.Gen.Hist.VM.Grove
