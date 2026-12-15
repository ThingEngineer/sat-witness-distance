import MatrixGrowth
namespace SatReview.Gen.Hist.VM.Matrix
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {xs ys : Signals} {p : Nat × Bits} {s i : Nat} {t : Bits}
theorem growthMono (c : Clock) {u v : Nat} (l : u ≤ v) :
    growth c u ≤ growth c v :=
  Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 l) 2)
    (Nat.mul_le_mul_left 4 (monotoneClock c l))
theorem weight (hi : i ≤ limit s) (a : (outputBits xs []).length ≤ s)
    (b : (outputBits ys []).length ≤ s) (h : (cellBits xs.length p t).length ≤ s)
    (x : Tile.signed xs) (y : Tile.signed ys) (v : p.snd.length = ys.length) :
    weights (logB xs ys p i).gates ≤ chargeRow s := by
  let g := tally i
  let z := MatchRow.written xs ys p.fst p.snd i g
  let w := desk z (part xs ys p i).next xs ys t []
  have k := stageOk g i xs ys p t [] x y (Nat.le_of_eq (tallyLen i).symm) v
  have l : z.length ≤ Flow.mass w := Flow.field (x:=w) (.head _)
  have e : weights (logB xs ys p i).gates ≤ z.length := by
    exact Nat.le_trans (Nat.le_add_right _ g.length) (Nat.le_of_eq (tapeWeight (logB xs ys p i).gates g).symm)
  exact Nat.le_trans e (Nat.le_trans l (Nat.le_trans (Flow.room k)
    (growthMono stage.clock (testSize hi a b h))))
theorem quota {n : Nat} (u : i+(n+1)*xs.length ≤ limit s) :
    (part xs ys p i).next+n*xs.length ≤ limit s := by
  rw [Nat.succ_mul,Nat.add_comm (n*xs.length),← Nat.add_assoc] at u
  exact Nat.le_trans (Nat.add_le_add_right (incrementBound xs ys p i) _) u
#print axioms growthMono
#print axioms weight
#print axioms quota
end SatReview.Gen.Hist.VM.Matrix
