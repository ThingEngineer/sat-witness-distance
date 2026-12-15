import DispatchReply
namespace SatReview.Gen.Hist.VM.Dispatch
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def cellFee {f g : Nat → Nat} (a : Budget f) (b : Budget g) :=
  together (together ((Budget.fixed 2).mul a) (Budget.fixed 1)) b
def initialFee (c : Clock) := cellFee Budget.size (cellFee (accounts packetClock)
  (cellFee (accounts c) (cellFee Budget.size (Budget.fixed (VM.pack (VM.zeros 7)).length))))
theorem source {x y b : Bits} {j : Nat} {c : Clock}
    (l : j ≤ leading x) (u : y.length ≤ packetClock.bound x.length)
    (v : b.length ≤ c.bound x.length) :
    (VM.pack (Selector.start ⟨x,y,b,tally j⟩ [])).length ≤
      cellCost x.length (cellCost (packetClock.bound x.length)
        (cellCost (c.bound x.length) (cellCost x.length (VM.pack (VM.zeros 7)).length))) := by
  have h {i t : Nat} {r : Bank} (z : Bits) (k : z.length ≤ i)
      (m : (VM.pack r).length ≤ t) : (VM.pack (z::r)).length ≤ cellCost i t := by
    rw [frameCost]
    exact Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left 2 k)) m
  have e := Nat.le_trans l (leadingLe x)
  have p : (tally j).length ≤ x.length := by rw [tallyLen]; exact e
  exact h x (Nat.le_refl _) (h y u (h b v (h (tally j) p (Nat.le_refl _))))
def price (c : Clock) (a : Piece) :=
  applyBudget (Flow.joinFee a.clock fee.clock).clock (initialFee c)
#print axioms source
end SatReview.Gen.Hist.VM.Dispatch
