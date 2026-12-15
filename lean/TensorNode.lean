import DispatchRandom
namespace SatReview.Gen.Hist.VM.Tensor
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def tag (a b c : Bool) := [a,b,c,true,true,true,true,true,true,false]
def node (i j k : Nat) (a b c : Bool) :=
  literal (tag a b c) ;; spill 1 0 ;; spill k 0 ;; spill j 0 ;; spill i 0 ;; put 0 true
theorem nodeOk {i j k d n : Nat} (x y z : Aux) (g : Bits) (r : Bank)
    (u : Start.Cell r 1 (Signal.digit n))
    (a : Start.Cell r i (outKey x)) (b : Start.Cell r j (outKey y)) (c : Start.Cell r k (outKey z))
    (w : (Signal.digit n).length ≤ d)
    (p : (outKey x).length ≤ d) (q : (outKey y).length ≤ d) (l : (outKey z).length ≤ d) :
    Good d (node i j k x.pos y.pos z.pos) (g::r)
      (pushGate (.maj x y z n false) g::r) := by
  let t := tag x.pos y.pos z.pos
  let s := packetWord (Signal.digit n) (t++g)
  let v := packetWord (outKey z) s
  let e := packetWord (outKey y) v
  exact (literalOk d t g r).next ((saveCell u (t++g) w).next ((saveCell c s l).next
    ((saveCell b v q).next ((saveCell a e p).next (Forge.write d [] (packetWord (outKey x) e) r true)))))
#print axioms nodeOk
end SatReview.Gen.Hist.VM.Tensor
