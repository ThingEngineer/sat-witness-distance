import TileSpec
namespace SatReview.Gen.Hist.VM.Tile
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def unitCode := Load ;; issue ;; Save ;; Signal.bump
def board (g : Bits) (i : Nat) (x u a b s : Bits) (r : Bank) :=
  g::Signal.digit i::x::[]::u::a::b::s::r
def signed (xs : Signals) := ∀ x, x ∈ xs → x.pos = true
theorem point {d i : Nat} (x y : Aux) (g u a b s : Bits) (r : Bank)
    (hx : x.pos = true) (hy : y.pos = true)
    (p : (outKey x).length ≤ d) (q : (outKey y).length ≤ d) (l : 2*(i+1) ≤ d) :
    Forge.Walk d 7 unitCode 1 (board g i (outKey x) u a b (token (outKey y) s) r)
      (board (issued x y i g) (i+1) (outKey x) (token (Signal.digit i) u) a b s r) := by
  let z := issued x y i g
  let k := Signal.digit i
  have v : k.length ≤ d := Nat.le_trans (binSize _)
    (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_succ _)) l)
  apply once [g,k,outKey x,[],u,a,b] (packetWord (outKey y) s) r
  exact (LoadOk g k (outKey x) u a b (outKey y) s r q).next
    ((issueOk g (u::a::b::s::r) hx hy p q v).next
      ((SaveOk z k (outKey x) (outKey y) u (a::b::s::r) v q).next
        (Signal.bumpOk l z (outKey x::[]::token k u::a::b::s::r))))
#print axioms point
end SatReview.Gen.Hist.VM.Tile
