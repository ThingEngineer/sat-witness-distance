import TensorStripe
namespace SatReview.Gen.Hist.VM.Tensor
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {d i : Nat}
def written (xs ys : Signals) (i : Nat) (g : Bits) := tape (grid xs ys i) g
theorem across (xs ys : Signals) (g u : Bits) (r : Bank)
    (hx : signed xs) (hy : signed ys) (p : Small xs d)
    (b : (outputBits ys []).length ≤ d) (l : 2*(patch xs ys i).next ≤ d) :
    Forge.Walk d 5 Tensor.rowCode xs.length (station g i u (outputBits xs []) ys r)
      (station (written xs ys i g) (patch xs ys i).next (pending (patch xs ys i).value u)
        [false] ys r) := by
  induction xs generalizing i g u with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons x xs ih =>
    let j := (arm x ys i).next
    have h : j ≤ (patch xs ys j).next := by
      rw [patchSize _ _ _]
      exact Nat.le_add_right _ _
    have v := stripe (i:=i) x ys g u (outputBits xs []) r (hx x (.head _)) hy (p x (.head _))
      b (Nat.le_trans (Nat.mul_le_mul_left 2 h) l)
    have w := ih (i:=j) (rowTape x ys i g) (pending (arm x ys i).value u)
      (fun z hz => hx z (.tail _ hz)) (fun z hz => p z (.tail _ hz)) l
    have t := v.append w
    rw [Nat.add_comm 1] at t
    rw [written,gridStep,tapeJoin,joinOut]
    exact t
def code := each 5 Tensor.rowCode ;; wipe 6
def entry (xs ys : Signals) (i : Nat) (g u : Bits) (r : Bank) :=
  station g i u (outputBits xs []) ys r
def result (xs ys : Signals) (i : Nat) (g u : Bits) (r : Bank) :=
  board (written xs ys i g) (patch xs ys i).next [] (pending (patch xs ys i).value u)
    [] [] [] r
theorem complete (xs ys : Signals) (g u : Bits) (r : Bank)
    (hx : signed xs) (hy : signed ys) (a : (outputBits xs []).length ≤ d)
    (b : (outputBits ys []).length ≤ d) (l : 2*(patch xs ys i).next ≤ d) :
    Good d code (Tensor.entry xs ys i g u r) (result xs ys i g u r) := by
  let z := written xs ys i g
  let k := Signal.digit (patch xs ys i).next
  let v := pending (patch xs ys i).value u
  have h := outputBounds xs []
  have t := across xs ys g u r hx hy (fun x m => Nat.le_trans (h.right.right x m) a) b l
  have w := Forge.Walk.exit [z,k,[],[],v] [] (outputBits ys []::[]::spare r) t (Nat.le_trans h.left a)
  exact w.next (clearAt [z,k,[],[],v,[]] (outputBits ys []) ([]::spare r) b)
#print axioms across
#print axioms complete
end SatReview.Gen.Hist.VM.Tensor
