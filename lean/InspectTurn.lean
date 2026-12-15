import InspectShape
namespace SatReview.Gen.Hist.VM.Inspect
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def tail (j f : Bits) (r : Bank) : Bank :=
  j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::[]::r
def port (g i z o : Bits) (xs : Bus) (r : Bank) :=
  cellsLike g i z o [] (Splice.buf xs.reverse) [] ++ (Roster.ticks xs.length::r)
theorem turn (g i z o : Bits) (xs : Bus) (r : Bank) (h : Rebuild.positiveBus xs) :
    Executes flipP (port g i z o xs r) (cellsLike g i z o [] [] (Splice.buf xs) ++ ([]::r)) := by
  let d := Flow.mass (port g i z o xs r)
  have u : (Splice.buf xs.reverse).length ≤ d := by
    apply Flow.field
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have t : (Roster.ticks xs.length).length ≤ d := by
    apply Flow.field
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have w := Nat.le_of_succ_le (Nat.le_trans (Nat.le_of_eq (markersLen xs.length [false]).symm) t)
  have b := transfers xs.reverse (Bypass.signsReady (fun x hx => h x ((reverseLists x xs).mp hx)) u)
    g i z o [] [] r []
  have e : List.reverseAux xs.reverse [] = xs := Job.sameBus _
  rw [e,show xs.reverse.length = xs.length from revLength xs []] at b
  exact Flow.charge (Forge.Walk.exit (cellsLike g i z o [] [] (Splice.buf xs)) [] r b w)
#print axioms turn
end SatReview.Gen.Hist.VM.Inspect
