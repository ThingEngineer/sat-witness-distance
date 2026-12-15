import TensorPoint
namespace SatReview.Gen.Hist.VM.Tensor
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {d i : Nat}
def rowTape (x : Aux) (ys : Signals) (i : Nat) (g : Bits) := tape (line x ys i) g
theorem along (x : Aux) (ys : Signals) (g u a b : Bits) (r : Bank)
    (hx : x.pos = true) (hy : signed ys) (p : (outKey x).length ≤ d) (q : Small ys d)
    (l : 2*(arm x ys i).next ≤ d) :
    Forge.Walk d 7 unitCode ys.length (board g i (outKey x) u a b (outputBits ys []) r)
      (board (rowTape x ys i g) (arm x ys i).next (outKey x)
        (pending (arm x ys i).value u) a b [false] r) := by
  induction ys generalizing i g u with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons y ys ih =>
    have h : i+4 ≤ (arm x ys (i+4)).next := by
      rw [armSize _ _ _]
      exact Nat.le_add_right _ _
    have v := point x y g u a b (outputBits ys []) r hx (hy y (.head _)) p (q y (.head _))
      (Nat.le_trans (Nat.mul_le_mul_left 2 h) l)
    have w := ih (i:=i+4) (issued x y i g) (token (Signal.digit (i+3)) u)
      (fun z hz => hy z (.tail _ hz)) (fun z hz => q z (.tail _ hz)) l
    have t := v.append w
    rw [Nat.add_comm 1] at t
    rw [rowTape,lineStep,tapeJoin]
    exact t
theorem rowDone (x : Aux) (ys : Signals) (g u a b : Bits) (r : Bank)
    (hx : x.pos = true) (hy : signed ys) (p : (outKey x).length ≤ d) (q : Small ys d)
    (l : 2*(arm x ys i).next ≤ d) (m : ys.length ≤ d) :
    Good d (each 7 unitCode) (board g i (outKey x) u a b (outputBits ys []) r)
      (board (rowTape x ys i g) (arm x ys i).next (outKey x)
        (pending (arm x ys i).value u) a b [] r) :=
  Forge.Walk.exit [rowTape x ys i g,Signal.digit (arm x ys i).next,outKey x,[],
    pending (arm x ys i).value u,a,b] [] (spare r) (along x ys g u a b r hx hy p q l) m
#print axioms along
#print axioms rowDone
end SatReview.Gen.Hist.VM.Tensor
