import HeightRank
namespace SatReview.Gen.Hist.VM.Broad
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def fee (L : Nat) (c : Clock) :=
  applyBudget (Series.feeH L).clock (together Budget.size
    (together ((Budget.fixed 18).mul (Flow.accounts c)) (Budget.fixed 1)))
def history (L : Nat) (c : Clock) : Piece := ⟨(Series.code L).code,(fee L c).clock⟩
variable (d : Input) (f : CNF d.n) (r : Bank) (L : Nat) (c : Clock)
def first := Series.input (Replay.job d) (prefixTape d) (putCNF f []) r
theorem tailBound : (VM.pack r).length ≤ Flow.mass (first d f r) := by
  unfold first Flow.mass arena Series.input Rebuild.bank Rebuild.home
  repeat apply Nat.le_trans _ (frameFits _ _).right
  exact Nat.le_refl _
theorem traced (v : Series.Valid (Replay.job d) (prefixTape d) f L)
    (t : (ownerBits (owners d)).length ≤ c.bound (VM.pack r).length) :
    Executes (history L c) (first d f r)
      (Series.output (Replay.job d) (prefixTape d) (putCNF f []) r) := by
  have k := Nat.le_trans t (monotoneClock c (tailBound d f r))
  have u := Nat.le_trans (Replay.tapeSmall d) (Nat.succ_le_succ (Nat.mul_le_mul_left 18 k))
  exact (Series.outputTime v r).grow (Nat.le_trans (monotoneClock (Series.feeH L).clock
    (Nat.add_le_add_left u (Flow.mass (first d f r)))) ((fee L c).covers _))
#print axioms tailBound
#print axioms traced
end SatReview.Gen.Hist.VM.Broad
