import GroveLayer
namespace SatReview.Gen.Hist.VM.Grove
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def passPair (s : Bool) := eat 7 ;; merge s ;; put 8 true
theorem forward {d i : Nat} (hi : K i ≤ d) (s : Bool) (x y : Aux)
    (hx : short d x) (hy : short d y) (g u v a b : Bits) (r : Bank) :
    Forge.Walk d 7 (passPair s) 1
      (station g i (signal x (signal y u)) v ++ ((true::true::a)::b::r))
      (station (tape (coupleLog s x y i).gates g) (i+1) u (signal (aux i) v) ++
        (a::(true::b)::r)) := by
  let p := station g i (signal x (signal y u)) v
  let q := station (tape (coupleLog s x y i).gates g) (i+1) u (signal (aux i) v)
  have t := dropBit d p a (b::r) true
  have m := mergeOk hi s x y hx hy g u v (a::b::r)
  exact once p (true::a) (b::r) (t.next (m.next (write d (q++[a]) b r true)))

theorem streamJoin (xs ys : Signals) (u : Bits) :
    stream (xs++ys) u = stream xs (stream ys u) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append,stream,ih,stream]
#print axioms forward
#print axioms streamJoin
end SatReview.Gen.Hist.VM.Grove
