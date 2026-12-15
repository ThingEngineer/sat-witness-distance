import DirectGuard
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
-- Bound all four live input lengths by s. Charge one probe and one
-- decrement even on the last iteration, and allow both exit costs.
def envelope (s t : Nat) :=
  13*(s+1)^1 + (76*(s+1)^1*t + 26*(s+1)^1)

theorem charges {x y b j s t T : Nat} (a : x ≤ s) (d : y ≤ s) (f : b ≤ s)
    (g : j ≤ s) (v : t ≤ T) : searchTime x y b j t ≤ envelope s T := by
  have u := atUnit (Nat.le_trans a (Nat.le_succ _))
  have w := atUnit (Nat.le_trans d (Nat.le_succ _))
  have z := atUnit (Nat.le_trans f (Nat.le_succ _))
  have r := atUnit (Nat.le_trans g (Nat.le_succ _))
  have p := Nat.succ_pos s
  have one := atConst p 1 1
  have X := atPlus (atFactor 2 u) one
  have Y := atPlus (atFactor 2 w) one
  have B := atPlus (atFactor 2 z) one
  have J := atPlus (atFactor 2 r) one
  have C := atPlus (atFactor 3 w) one
  have A := atPlus (atPlus (atPlus X B) J) C
  have copy := atPlus (atPlus (atPlus C Y) Y) C
  have cost := atPlus (atFactor 16 w) (atConst p 7 1)
  have check := atPlus (atPlus cost one)
    (atPlus (atPlus (atPlus w w) cost) (atConst p 5 1))
  have W := atPlus w one
  have step := atPlus (atPlus (atFactor 4 w) (atConst p 2 1)) W
  have unit := atPlus (atPlus copy check) step
  have hit := atPlus (atPlus (atPlus (atPlus (atPlus Y Y) X) W) (atPlus z one)) (atPlus r one)
  have miss := atPlus (atPlus (atPlus W X) B) J
  exact Nat.add_le_add A (Nat.add_le_add (Nat.mul_le_mul unit v) (atPlus hit miss))
#print axioms charges
end SatReview.Gen.Hist.VM.Direct
