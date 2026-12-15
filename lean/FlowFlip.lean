import Flowclockwise
namespace SatReview.Gen.Hist.VM.Flow
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def flipP : Piece := ⟨(each 14 Transfer).code,Forge.price (each 14 Transfer)⟩
def spun (g i z o v q m : Bits) (r : Bank) :=
  cellsLike g i z o [] [] v ++ ([]::[]::q::[]::m::[]::[]::[]::r)

theorem flipOk {d n : Nat} (g i z o q : Bits) (r : Bank) (xs : Bus)
    (h : Trial.Ready d xs) (l : xs.length = n+1) :
    Executes flipP
      (cellsLike g i z o [] (Trial.pack xs.reverse []) [] ++
        (Roster.ticks (n+1)::[]::q::[]::Roster.ticks n::[]::[]::[]::r))
      (spun g i z o (Trial.pack xs []) q (Roster.ticks n) r) := by
  let tailB := []::q::[]::Roster.ticks n::[]::[]::[]::r
  let a := cellsLike g i z o [] (Trial.pack xs.reverse []) [] ++ (Roster.ticks (n+1)::tailB)
  have len : xs.reverse.length = n+1 := (revLength _ []).trans l
  have u : (Trial.pack xs.reverse []).length ≤ mass a := by
    apply field
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have w : (Roster.ticks (n+1)).length ≤ mass a := by
    apply field
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have k := Nat.le_of_succ_le (Nat.le_trans (Nat.le_of_eq (markersLen (n+1) [false]).symm) w)
  have p := transfers xs.reverse (Bypass.signsReady (fun x hx => (readyRev h x hx).left) u)
    g i z o [] [] tailB []
  have eqn : List.reverseAux xs.reverse [] = xs := Job.sameBus xs
  rw [len,eqn] at p
  exact charge (Forge.Walk.exit (cellsLike g i z o [] [] (Trial.pack xs [])) [] tailB p k)
#print axioms flipOk
end SatReview.Gen.Hist.VM.Flow
