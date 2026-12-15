import QueryActive
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
open Iso.Budget
def rowCeiling (p : Nat) := (2*p+2)*3*p+p+p
def footprintFee {F : Nat → Nat} (f : Budget F) : Budget (fun i => rowCeiling (F i)) :=
  let w := ((fixed 2).mul f).add (fixed 2)
  ((((w.mul (fixed 3)).mul f).add f).add f)

theorem compactFootprint {n : Nat} {g : CNF n} {p : Nat} (a : trueTriples g)
    (e : (putCNF g []).length ≤ p) : rowMass (compactRows g) ≤ rowCeiling p := by
  have h := Nat.le_trans (declaredBound g []) e
  have k := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ (n+2)) (inputMinimum g)) e
  have s := compactLimit g a (Nat.le_trans h (Nat.le_of_lt (Walsh.expLarge p))) []
  rw [List.length_nil,Nat.zero_add] at s
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_trans s (Nat.mul_le_mul_left _ k)) h) k

theorem materializedBound {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (v : HistoryState) (sh : shrinking q (instanceAt q g) v) :
    rowMass (efficient (atStage (instanceAt q g) v)) ≤
      (footprintFee (packetFee q m)).clock.bound (putCNF g []).length := by
  have a := (getScale (params q m)).size.pays (putCNF g [])
  rw [scaleExact] at a
  have u := Walsh.liftBoundAt (votePacket (fitsScale _ _) sh) a
  rw [efficientExact,compact]
  exact Nat.le_trans (compactFootprint (classTriples _) (Nat.le_trans (Nat.le_succ _) u))
    ((footprintFee (packetFee q m)).covers _)
#print axioms compactFootprint
#print axioms materializedBound
end SatReview.Gen.Hist.VM.Query
