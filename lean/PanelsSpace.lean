import PanelsCover
namespace SatReview.Gen.Hist.VM.Panels
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {b : Gen.Block} {xs : Signals} {i c s : Nat} {g y u : Bits} {r : Bank}
def space (s : Nat) := (2*Matrix.bound s+1)*24+s
def spaceCost : Budget space :=
  together ((together ((Budget.fixed 2).mul (together Budget.size ((Budget.fixed 2).mul Budget.size)))
    (Budget.fixed 1)).mul (Budget.fixed 24)) Budget.size
theorem paid (h : Cover b xs i (c+1) g y u r s) :
    Flow.mass (Panels.start b xs i c g y u r) ≤ space s := by
  let cells := arena (Panels.start b xs i c g y u [])
  have m : s ≤ Matrix.bound s := Nat.le_add_right _ _
  have e := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Cross.rowTape _ _)) h.gates
  have hg := Nat.le_trans e m
  have hi : (Signal.digit i).length ≤ Matrix.bound s :=
    Nat.le_trans (binSize _) (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_trans h.key e))
      (Nat.le_add_left _ _))
  have ha := Nat.le_trans h.addr m
  have hw := Nat.le_trans h.width m
  have hc : (Roster.ticks c).length ≤ Matrix.bound s := Nat.le_trans (Nat.le_of_succ_le h.copies) m
  have ht := Nat.le_trans h.table m
  have hd := Nat.le_trans h.dim m
  have hy := Nat.le_trans h.src m
  have hu := Nat.le_trans (Nat.le_trans (pendingGrows _ _) h.terms) m
  have p : ∀ z, z ∈ cells → z.length ≤ Matrix.bound s := by
    repeat (apply Series.cell; first | assumption | exact Nat.zero_le _)
    intro z hz
    cases hz
  exact Nat.le_trans (Series.rooms cells r p) (Nat.add_le_add_left h.rest _)
#print axioms paid
end SatReview.Gen.Hist.VM.Panels
