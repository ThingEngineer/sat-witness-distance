import GroveLoad
namespace SatReview.Gen.Hist.VM.Grove
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def second (s p q : Bool) := fetch 5 3 ;; emitCouple s p q ;; push
def first (s p : Bool) := fetch 5 2 ;; Forge.fork 5 (second s p)
def merge (s : Bool) := Forge.fork 5 (first s)

def station (g : Bits) (i : Nat) (u v : Bits) : Bank := [g,evenKey i,[],[],[],u,v]
theorem mergeOk {i d : Nat} (hi : K i ≤ d) (s : Bool) (x y : Aux)
    (hx : short d x) (hy : short d y) (g u v : Bits) (r : Bank) :
    Good d (merge s) (station g i (signal x (signal y u)) v ++ r)
      (station (tape (coupleLog s x y i).gates g) (i+1) u (signal (aux i) v) ++ r) := by
  have t := (fetchSecond i x y hy g u v r).next
    ((coupleOk s x y g (u::v::r) hx hy hi).next (pushOk hi x y hx hy _ u v r))
  have b := chooseBit [g,evenKey i,keyA x,[],[]] (packetWord (keyA y) u)
    (v::r) y.pos (second s x.pos) t
  exact chooseBit [g,evenKey i,[],[],[]] (packetWord (keyA x) (signal y u))
    (v::r) x.pos (first s) ((fetchFirst i x hx g (signal y u) v r).next b)
#print axioms mergeOk
end SatReview.Gen.Hist.VM.Grove
