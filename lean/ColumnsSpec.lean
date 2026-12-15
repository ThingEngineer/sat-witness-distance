import ColumnsReverse
namespace SatReview.Gen.Hist.VM.Columns
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def reserve (w : Bits) := eachA (fun _ => special) w
def log (w : Bits) : Logged (reserve w) := eachLog (fun _ => specialLog) _
def made (w : Bits) (i : Nat) (g : Bits) := tape (Columns.log w i).gates g
theorem advance (b : Bool) (w : Bits) (i : Nat) (g : Bits) :
    made (b::w) i g = made w (i+1) (pushGate (.alloc (liftA (aux i))) g) := by
  have t : (Columns.log (b::w) i).gates =
      Gate.alloc (liftA (aux i))::(Columns.log w (i+1)).gates :=
    congrArg (List.cons (Gate.alloc (liftA (aux i)))) (Tile.emptyRight _)
  rw [made,t]
  rfl
theorem count (w : Bits) (i : Nat) :
    (reserve w i).next = i+w.length ∧ (reserve w i).value.length = w.length := by
  refine ⟨?_,eachLength _ _ _⟩
  induction w generalizing i with
  | nil => rfl
  | cons _ w ih => exact (ih (i+1)).trans (Nat.add_right_comm i 1 w.length)
theorem positive (w : Bits) (i : Nat) : Tile.signed (reserve w i).value := by
  induction w generalizing i with
  | nil => intro x h; cases h
  | cons _ w ih =>
    intro x h
    have z : x ∈ aux i::(reserve w (i+1)).value := h
    cases z with
    | head => rfl
    | tail _ t => exact ih _ _ t
theorem fresh (w : Bits) (i : Nat) (g : Bits) (p : i ≤ g.length) :
    (reserve w i).next ≤ (made w i g).length :=
  Cross.keepKeys (eachM (fun _ => specialM) w) (Columns.log w) p
#print axioms advance
#print axioms count
#print axioms positive
#print axioms fresh
end SatReview.Gen.Hist.VM.Columns
