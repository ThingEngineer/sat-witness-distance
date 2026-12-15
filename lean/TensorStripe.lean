import TensorLine
namespace SatReview.Gen.Hist.VM.Tensor
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {d i : Nat}
def rowCode := Tile.Row ;; each 7 unitCode ;; wipe 2
def station (g : Bits) (i : Nat) (u a : Bits) (ys : Signals) (r : Bank) :=
  board g i [] u a (outputBits ys []) [] r
theorem stripe (x : Aux) (ys : Signals) (g u a : Bits) (r : Bank)
    (hx : x.pos = true) (hy : signed ys) (p : (outKey x).length ≤ d)
    (b : (outputBits ys []).length ≤ d) (l : 2*(arm x ys i).next ≤ d) :
    Forge.Walk d 5 Tensor.rowCode 1 (station g i u (token (outKey x) a) ys r)
      (station (rowTape x ys i g) (arm x ys i).next (pending (arm x ys i).value u) a ys r) := by
  let z := rowTape x ys i g
  let k := Signal.digit (arm x ys i).next
  let v := pending (arm x ys i).value u
  let w := outputBits ys []
  have h := outputBounds ys []
  have t := rowDone x ys g u a w r hx hy p (fun y m => Nat.le_trans (h.right.right y m) b)
    l (Nat.le_trans h.left b)
  apply once [g,Signal.digit i,[],[],u] (packetWord (outKey x) a) (w::[]::spare r)
  exact (Tile.RowOk g (Signal.digit i) u (outKey x) a w (spare r) p b).next
    (t.next (clearAt [z,k] (outKey x) ([]::v::a::w::[]::spare r) p))
#print axioms stripe
end SatReview.Gen.Hist.VM.Tensor
