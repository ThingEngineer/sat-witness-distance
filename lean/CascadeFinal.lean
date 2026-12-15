import CascadeLengths
namespace SatReview.Gen.Hist.VM.Cascade
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem fresh (b : Gen.Block) (xs : Signals) (i n : Nat) (g : Bits) (p : i ≤ g.length) :
    (value b xs i n).next ≤ (Cascade.print b xs i n g).length :=
  Cross.keepKeys (axisM _ _) (axisLog _ _) p
theorem done (b : Gen.Block) (xs : Signals) (i n s : Nat) (g : Bits) (p : i ≤ g.length)
    (l : b.width*(n+1) ≤ xs.length) (e : (Cascade.print b xs i n g).length ≤ s) :
    short (value b xs i n).value s ∧ Tile.signed (value b xs i n).value := by
  have h := Nat.le_trans (fresh b xs i n g p) e
  cases n with
  | zero =>
    have t := first b xs i g (enough l)
    rw [t.right.left]
    rw [t.right.right] at e
    exact ⟨fixed b xs i s g p e,Duplex.sideSigned _ _ _⟩
  | succ n =>
    have t := step b xs i n g (enough l)
    dsimp only at t
    rw [t.left] at h
    rw [t.right.left]
    exact ⟨productShort _ _ _ _ h,Tensor.positive _ _ _⟩
theorem earlier (gs : Gates) (g : Bits) : g.length ≤ (tape gs g).length :=
  Nat.le_trans (Nat.le_add_right _ _) (Cross.rowTape _ _)
theorem restStep (b : Gen.Block) (xs : Signals) (n : Nat) :
    rest b xs (n+1) = rest b (xs.drop b.width) n := by
  rw [rest,rest,Duplex.dropTwice,Nat.mul_succ b.width (n+1),Nat.add_comm]
#print axioms fresh
#print axioms done
#print axioms earlier
#print axioms restStep
end SatReview.Gen.Hist.VM.Cascade
