import TrialReverse
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
namespace Job
theorem sameBus (xs : Bus) : xs.reverse.reverse = xs := by
  have h : xs ++ [] = xs := by
    induction xs with
    | nil => rfl
    | cons x _ ih => exact congrArg (List.cons x) ih
  exact (mirror xs [] []).trans h

variable (a : Job)
def arranged (g : Bits) := staging (tape a.records g) (valKey a.circuit.next)
  (digitsOf a.circuit.value.snd) (valKey (a.e+1)) (valKey (a.e+2))
  (remaining a.v a.w) [] (pack a.circuit.value.fst []) [] (pack a.xs [])

theorem align {d : Nat} (h : a.Room d) (g tailBits : Bits) (r : Bank) :
    Good d (each 15 turn) (a.finish g ++ ([]::markers a.w (false::tailBits)::r))
      (a.arranged g ++ (tailBits::r)) := by
  have b := h.result (Nat.le_refl _)
  have l : a.xs.reverse.length = a.w := revLength a.xs []
  have u := turns (a.D a.w) a.xs.reverse b.left (readyRev h.inputs)
    (b.right.trans l.symm) (tape a.records g) (valKey a.circuit.next)
    (digitsOf a.circuit.value.snd) (valKey (a.e+1)) (valKey (a.e+2))
    (remaining a.v a.w) tailBits r [] []
  have twiceBack : List.reverseAux a.xs.reverse [] = a.xs := sameBus _
  rw [twiceBack,b.right] at u
  exact Forge.Walk.exit (a.arranged g) tailBits r u h.width
end Job
#print axioms Job.sameBus
#print axioms Job.align
end SatReview.Gen.Hist.VM.Trial
