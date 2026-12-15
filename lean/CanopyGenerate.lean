import CanopySeed
namespace SatReview.Gen.Hist.VM.Canopy
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove
def leafCode := buildCount ;; allocateCode
def names (j i : Nat) := allocateLeaves j i
def declarations (j i : Nat) := (leafLog (List.range (2^j)) i).gates
def populated (g : Bits) (j i : Nat) :=
  Grove.stage (tape (declarations j i) g) (names j i).next (names j i).value

theorem leafCodeOk {d i j : Nat} (g : Bits) (r : Bank)
    (h : 2^j ≤ d) (l : j+1 ≤ d) (b : K (i+2^j) ≤ d) :
    Good d leafCode (entry g i j r) (populated g j i ++ (markers j [false]::[]::r)) := by
  let js := List.range (2^j)
  have eqn : js.length = 2^j := rangeSize _
  have v := allocateOk (i:=i) js (d:=d) (by rw [eqn]; exact b)
    (by rw [eqn]; exact h) g (markers j [false]::[]::r)
  rw [eqn] at v
  exact (countOk g i r h l).next v

theorem namesShort {d i j : Nat} (b : K (i+2^j) ≤ d) :
    small d (names j i).value :=
  (leafSigns (i:=i) (d:=d) (List.range (2^j)) (by rw [rangeSize]; exact b)).right
#print axioms leafCodeOk
#print axioms namesShort
end SatReview.Gen.Hist.VM.Canopy
