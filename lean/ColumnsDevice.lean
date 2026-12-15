import ColumnsAllocate
namespace SatReview.Gen.Hist.VM.Columns
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem small {d i : Nat} (w : Bits) (l : 2*(i+w.length) ≤ d) :
    Small (reserve w i).value d := by
  induction w generalizing i with
  | nil => intro x h; cases h
  | cons _ w ih =>
    intro x h
    have z : x ∈ aux i::(reserve w (i+1)).value := h
    cases z with
    | head =>
      exact Nat.le_trans (binSize (2*i)) (Nat.le_trans
        (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)) l)
    | tail _ t =>
      have m : 2*(i+1+w.length) ≤ d := by rw [Nat.add_right_comm i 1]; exact l
      exact ih m _ t
def code := put 2 false ;; each 3 body ;; reverseCode
def input (w : Bits) (i : Nat) (g : Bits) (r : Bank) :=
  base g i [] (Roster.ticks w.length) ([]::r)
def output (w : Bits) (i : Nat) (g : Bits) (r : Bank) :=
  stack (made w i g) (Signal.digit (reserve w i).next) [] (outputBits (reserve w i).value []) r
def device : Piece := ⟨Columns.code.code,(applyBudget (Forge.price Columns.code) MatchRow.budget).clock⟩
theorem generated (w : Bits) (i : Nat) (g : Bits) (r : Bank) (p : i ≤ g.length) :
    Executes device (Columns.input w i g r) (Columns.output w i g r) := by
  let x := Columns.input w i g r
  let s := Flow.mass x
  let d := MatchRow.capacity s
  have a : (Roster.ticks w.length).length ≤ s := Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.head _))))
  rw [Roster.ticks,markersLen] at a
  have u : w.length ≤ s := Nat.le_trans (Nat.le_add_right _ _) a
  have b : i ≤ s := Nat.le_trans p (Flow.field (x:=x) (.head _))
  have l : 2*(i+w.length) ≤ d := Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add b u))
    (Nat.le_add_left _ _)
  let t := reserve w i
  let z := made w i g
  have m : w.length ≤ d := Nat.le_trans u (Nat.le_add_right _ _)
  have h := Forge.Walk.exit [z,Signal.digit t.next,pending t.value [false]] [] ([]::r)
    (walk w g [false] ([]::r) l) m
  have y := reverseOk t.value z (Signal.digit t.next) [] r (small w l)
    (Nat.le_trans (Nat.le_of_eq (count w i).right) m)
  have k : Good d Columns.code x (Columns.output w i g r) :=
    (write d [g,Signal.digit i] [] (Roster.ticks w.length::[]::r) false).next (h.next y)
  exact k.sound.grow (Nat.le_trans (Columns.code.paid.covers d)
    ((applyBudget (Forge.price Columns.code) MatchRow.budget).covers s))
#print axioms small
#print axioms generated
end SatReview.Gen.Hist.VM.Columns
