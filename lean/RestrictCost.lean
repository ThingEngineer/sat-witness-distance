import RestrictLoop
namespace SatReview.Gen.Hist.VM.Restrict
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def allowance := Budget.size.add (Budget.size.mul (((Budget.fixed 2).mul (Budget.fixed 1)).add
  (((Budget.fixed 2).mul (Budget.size.add (Budget.fixed 5))).add (Budget.fixed 0))))
def repeatP (m : Program) := Forge.each 13 (Cascade.block (roundP m))
def feeOuter (m : Program) := applyBudget (Forge.price (repeatP m)) allowance
def searchP (m : Program) : Piece := ⟨(repeatP m).code,(feeOuter m).clock⟩

theorem initialBound (n : Nat) (s : SelfReduce.Node) (k u : Nat) (b : Bits) (r : Bank) :
    n ≤ Flow.mass (hold n n s k u b r) := by
  have h : (unary n []).length ≤ Flow.mass (hold n n s k u b r) := by
    apply Flow.field
    unfold hold stateBank PrepareInput
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  rw [unarySize] at h
  exact Nat.le_trans (Nat.le_succ _) h

theorem complete (m : Program) {n L : Nat} (k u : Nat)
    (c : m.clock.bound (SelfReduce.space n L) ≤ u) (s : SelfReduce.Node)
    (h : SelfReduce.Fits n L n s) (b z : Bits) (l : b.length = n*(k*u)) (r : Bank) :
    Executes (searchP m) (hold n n s k u (b++z) r)
      (endBank n (SelfReduce.search n (k*u) (BoostSAT.judge m u k) n s b) k u z r) := by
  let d := Flow.mass (hold n n s k u (b++z) r)
  let D := d + d*gain d
  have p := initialBound n s k u (b++z) r
  have q : gain n ≤ gain d := Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right p _)) _) _
  have w : d + n*gain n ≤ D := Nat.add_le_add_left (Nat.mul_le_mul p q) _
  have a := Forge.finish (outer m k u c n s h b z l r w) (Nat.le_trans p (Nat.le_add_right _ _))
  exact a.sound.grow (Nat.le_trans ((repeatP m).paid.covers D) ((feeOuter m).covers d))
#print axioms initialBound
#print axioms complete
end SatReview.Gen.Hist.VM.Restrict
