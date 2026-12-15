import HarvestDouble
namespace SatReview.Gen.Hist.VM.Harvest
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def expand := each 0 digitCode
theorem read {d : Nat} (r : Bank) (x t z : Bits) (h : Selector.val x ≤ d) :
    Forge.Walk d 0 digitCode x.length (Harvest.buf (frame (rev x t) z) 0 r)
      (Harvest.buf (frame t z) (Selector.val x) r) := by
  induction x generalizing t with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons v x ih =>
    have l := Nat.mul_le_mul_right (Selector.val x) (show 1 ≤ 2 by decide)
    rw [Nat.one_mul] at l
    have p := Nat.le_trans l (Nat.le_trans (Nat.le_add_left _ (bit v)) h)
    exact (ih (v::t) p).append (digitOk p v (frame t z) r)
def expandFee := applyBudget (Forge.price Harvest.expand) (together Budget.size Budget.size)
def runLimit : Piece := ⟨Harvest.expand.code,expandFee.clock⟩
theorem expandOk (n : Nat) (z : Bits) (r : Bank)
    (h : n ≤ Flow.mass (Harvest.buf (putNumber n z) 0 r)+Flow.mass (Harvest.buf (putNumber n z) 0 r)) :
    Executes runLimit (Harvest.buf (putNumber n z) 0 r) (Harvest.buf z n r) := by
  let u := Flow.mass (Harvest.buf (putNumber n z) 0 r)
  have t := Harvest.read r (Forge.binary n) [] z (Nat.le_trans (Nat.le_of_eq (binValue n)) h)
  rw [binValue] at t
  have j := Forge.Walk.exit [] z ([]::[]::[]::tally n::[]::[]::[]::r) t
    (Nat.le_trans (binSize _) h)
  exact j.sound.grow (Nat.le_trans (Harvest.expand.paid.covers (u+u)) (expandFee.covers u))
def convert := Flow.join runLimit Survey.turn
theorem convertOk (n : Nat) (z : Bits) (r : Bank)
    (h : n ≤ Flow.mass (Harvest.buf (putNumber n z) 0 r)+Flow.mass (Harvest.buf (putNumber n z) 0 r)) :
    Executes Harvest.convert (Harvest.buf (putNumber n z) 0 r)
      (z::[]::[]::[]::[]::[]::[]::Roster.ticks n::r) :=
  Flow.link (expandOk n z r h) (Survey.turnOk z [] [] [] n r)
#print axioms read
#print axioms expandOk
#print axioms convertOk
end SatReview.Gen.Hist.VM.Harvest
