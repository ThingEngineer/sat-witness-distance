import SignalKeys
namespace SatReview.Gen.Hist.VM.Signal
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def tag := [false,true,true,true,true,true,true,true,false]
def bridge := literal tag ;; spill 1 0 ;; spill 2 0 ;; put 0 false ;; put 0 true
def pair (i j : Nat) : Gates := [.alloc (liftA (aux i)),.bridge (plain j) (aux i)]
def writePair := simple 1 false true ;; bridge
theorem bridgeOk {d i j : Nat} (g : Bits) (r : Bank)
    (p : (digit i).length ≤ d) (q : (valKey j).length ≤ d) :
    Good d bridge (g::digit i::valKey j::r)
      (pushGate (.bridge (plain j) (aux i)) g::digit i::valKey j::r) := by
  let t := digit i::valKey j::r
  let s := tag++g
  let y := packetWord (digit i) s
  let z := packetWord (valKey j) y
  have a : Start.Cell t 1 (digit i) := ⟨[],valKey j::r,rfl,rfl⟩
  have b : Start.Cell t 2 (valKey j) := ⟨[digit i],r,rfl,rfl⟩
  exact (literalOk d tag g t).next ((saveCell a s p).next ((saveCell b y q).next
    ((write d [] z t false).next (write d [] (false::z) t true))))
theorem writeOk {d i j : Nat} (g : Bits) (r : Bank)
    (p : (digit i).length ≤ d) (q : (valKey j).length ≤ d) :
    Good d writePair (g::digit i::valKey j::r)
      (tape (pair i j) g::digit i::valKey j::r) := by
  have a := simpleOk (d:=d) (i:=1) (r:=digit i::valKey j::r)
    (liftA (aux i)) g false ⟨[],valKey j::r,rfl,rfl⟩ p
  exact a.next (bridgeOk _ r p q)
#print axioms bridgeOk
#print axioms writeOk
end SatReview.Gen.Hist.VM.Signal
