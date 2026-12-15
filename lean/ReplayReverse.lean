import ReplayOwners
namespace SatReview.Gen.Hist.VM.Replay
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def strip : Piece := ⟨(each 14 Take).code,Forge.price (each 14 Take)⟩
def plainBank (g i z o : Bits) (xs : Bus) (r : Bank) :=
  cellsLike g i z o (Roster.ticks xs.length) (Trial.pack xs []) [] ++ ([]::r)
theorem stripOk (g i z o : Bits) (xs : Bus) (r : Bank) :
    Executes strip (cellsLike g i z o [false] [] [] ++ (ownerBits xs.reverse::r))
      (plainBank g i z o xs r) := by
  let p := cellsLike g i z o [false] [] [] ++ (ownerBits xs.reverse::r)
  have h : (ownerBits xs.reverse).length ≤ Flow.mass p := by
    apply Flow.field
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have b := busWalk xs.reverse [] g i z o 0 r h
  have l := Nat.le_trans (busLength xs.reverse) h
  have e : List.reverseAux xs.reverse [] = xs := Job.sameBus _
  rw [e,Nat.zero_add,show xs.reverse.length = xs.length from revLength xs []] at b
  exact Flow.charge (Forge.Walk.exit
    (cellsLike g i z o (Roster.ticks xs.length) (Trial.pack xs []) []) [] r b
    (Nat.le_trans (Nat.le_of_eq (revLength xs []).symm) l))

theorem signs (e : Nat) : Rebuild.positiveBus (rankBus e) := by
  have incl (xs ys : Bus) (x : Wire) (h : x ∈ xs) : x ∈ xs++ys := by
    induction xs with
    | nil => cases h
    | cons a xs ih =>
      cases h with
      | head => exact .head _
      | tail _ k => exact .tail _ (ih k)
  exact fun x hx => positive e x (incl _ _ x hx)
#print axioms stripOk
#print axioms signs
end SatReview.Gen.Hist.VM.Replay
