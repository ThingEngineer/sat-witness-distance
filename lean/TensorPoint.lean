import TensorSpec
namespace SatReview.Gen.Hist.VM.Tensor
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def unitCode := Tile.Load ;; issue ;; Tile.Save ;; Signal.bump
def board (g : Bits) (i : Nat) (x u a b s : Bits) (r : Bank) :=
  Tile.board g i x u a b s (spare r)
def signed := Tile.signed
theorem point {d i : Nat} (x y : Aux) (g u a b s : Bits) (r : Bank)
    (hx : x.pos = true) (hy : y.pos = true)
    (p : (outKey x).length ≤ d) (q : (outKey y).length ≤ d) (l : 2*(i+4) ≤ d) :
    Forge.Walk d 7 unitCode 1 (board g i (outKey x) u a b (token (outKey y) s) r)
      (board (issued x y i g) (i+4) (outKey x) (token (Signal.digit (i+3)) u) a b s r) := by
  let z := issued x y i g
  let k := Signal.digit (i+3)
  have v : k.length ≤ d := Nat.le_trans (binSize _)
    (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_succ _)) l)
  apply once [g,Signal.digit i,outKey x,[],u,a,b] (packetWord (outKey y) s) (spare r)
  apply (Tile.LoadOk g _ (outKey x) u a b (outKey y) s (spare r) q).next
  have step : Good d issue (g::Signal.digit i::outKey x::outKey y::u::a::b::s::spare r)
      (z::k::outKey x::outKey y::u::a::b::s::spare r) := by
    cases x with
    | mk j f => cases y with
      | mk n t =>
        cases f <;> cases t <;> cases hx <;> cases hy
        exact issueOk j n g u a b s r p q l
  exact step.next ((Tile.SaveOk z k (outKey x) (outKey y) u (a::b::s::spare r) v q).next
    (Signal.bumpOk l z (outKey x::[]::token k u::a::b::s::spare r)))
#print axioms point
end SatReview.Gen.Hist.VM.Tensor
