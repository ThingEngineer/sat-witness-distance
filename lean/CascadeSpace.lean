import CascadeFinal
namespace SatReview.Gen.Hist.VM.Cascade
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def frameSize (n : Nat) := 2*Cascade.span n+1
def room (n : Nat) := n+1+2*n+Cascade.span n+frameSize n*n
def volume (n : Nat) := (2*Cascade.room n+1)*23+n
def spanFee : Budget Cascade.span :=
  together ((together ((Budget.fixed 2).mul ((Budget.fixed 2).mul Budget.size))
    (Budget.fixed 2)).mul Budget.size) (Budget.fixed 1)
def roomFee : Budget Cascade.room :=
  let f := together ((Budget.fixed 2).mul spanFee) (Budget.fixed 1)
  together (together (together (together Budget.size (Budget.fixed 1)) ((Budget.fixed 2).mul Budget.size)) spanFee)
    (f.mul Budget.size)
def volumeFee : Budget volume :=
  together ((together ((Budget.fixed 2).mul roomFee) (Budget.fixed 1)).mul (Budget.fixed 23)) Budget.size
theorem contains (n : Nat) :
    n+1 ≤ Cascade.room n ∧ 2*n ≤ Cascade.room n ∧ Cascade.span n ≤ Cascade.room n ∧
    frameSize n*n ≤ Cascade.room n := by
  unfold Cascade.room
  refine ⟨?_,?_,?_,Nat.le_add_left _ _⟩
  · apply Nat.le_trans _ (Nat.le_add_right _ _)
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    exact Nat.le_add_right _ _
  · exact Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  · exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
structure Cover (b : Gen.Block) (xs : Signals) (i n j : Nat) (g s : Bits) (r : Bank) (D : Nat) : Prop where
  key : i ≤ g.length
  addr : (outputBits xs []).length ≤ D
  width : (Duplex.ticks b).length ≤ D
  cnt : n+j ≤ D
  table : (Duplex.enc b).length ≤ D
  dim : (Duplex.dim b).length ≤ D
  saved : s.length ≤ frameSize D*j
  tail : (VM.pack r).length ≤ D
  gates : (Cascade.print b xs i n g).length ≤ D
#print axioms contains
end SatReview.Gen.Hist.VM.Cascade
