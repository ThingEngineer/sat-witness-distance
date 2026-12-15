import CascadeSpace
namespace SatReview.Gen.Hist.VM.Cascade
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {b : Gen.Block} {xs : Signals} {i n j D : Nat} {g s : Bits} {r : Bank}
theorem paid (b : Gen.Block) (xs : Signals) (i c j D : Nat) (g s : Bits) (r : Bank)
    (a : (outputBits xs []).length ≤ D) (w : (Duplex.ticks b).length ≤ D)
    (t : (Duplex.enc b).length ≤ D) (m : (Duplex.dim b).length ≤ D)
    (p : i ≤ g.length) (e : g.length ≤ D) (l : c ≤ D) (z : j ≤ D)
    (u : s.length ≤ frameSize D*j) (v : (VM.pack r).length ≤ D) :
    Flow.mass (Duplex.entry b xs i c g (Roster.ticks j) s [] r) ≤ volume D := by
  let cells := arena (Duplex.entry b xs i c g (Roster.ticks j) s [] [])
  have k := contains D
  have q := Nat.le_trans (Nat.le_succ D) k.left
  have hg := Nat.le_trans e q
  have hi : (Signal.digit i).length ≤ Cascade.room D :=
    Nat.le_trans (binSize _) (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_trans p e)) k.right.left)
  have ha := Nat.le_trans a q
  have hw := Nat.le_trans w q
  have ht := Nat.le_trans t q
  have hm := Nat.le_trans m q
  have hc : (Roster.ticks c).length ≤ Cascade.room D := by
    rw [Roster.ticks,markersLen]; exact Nat.le_trans (Nat.succ_le_succ l) k.left
  have hj : (Roster.ticks j).length ≤ Cascade.room D := by
    rw [Roster.ticks,markersLen]; exact Nat.le_trans (Nat.succ_le_succ z) k.left
  have hs := Nat.le_trans u (Nat.le_trans (Nat.mul_le_mul_left _ z) k.right.right.right)
  have y : ∀ x, x ∈ cells → x.length ≤ Cascade.room D := by
    repeat (apply Series.cell; first | assumption | exact Nat.zero_le _)
    intro x hx
    cases hx
  exact Nat.le_trans (Series.rooms cells r y) (Nat.add_le_add_left v _)
#print axioms paid
end SatReview.Gen.Hist.VM.Cascade
