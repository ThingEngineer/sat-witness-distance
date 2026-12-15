import MaskInput
namespace SatReview.Gen.Hist.VM.Mask
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy
structure Valid (a : Data) : Prop where
  positive : Every Grove.positive a.xs
  length : a.xs.length = 2^a.r
  limit : a.ys.length ≤ a.xs.length
  matchesAt : ∀ u, u < a.xs.length → a.ys.getD u 0 = a.f u

theorem paid {a : Data} {g : Bits} {i : Nat} (h : Valid a) (hi : i ≤ g.length)
    (v : Bits) (r : Bank) :
    let s := bytes a g i v r
    Safe a (cap s) ∧ K (i+2^a.r*a.r) ≤ cap s := by
  let s := bytes a g i v r
  have b := fieldsFit a g i v r
  have big : s ≤ cap s := by
    have x := Nat.mul_le_mul_right (s+s*s) (by decide : 1 ≤ 2)
    rw [Nat.one_mul] at x
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans x (Nat.le_succ _))
  have w := b.right.right.left
  have r0 := b.right.right.right.left
  have t := Nat.le_trans b.right.left big
  have y := Nat.le_trans b.right.right.right.right big
  have c : 2^a.r ≤ s := Nat.le_trans (Nat.le_of_eq h.length.symm) (Nat.le_of_succ_le w)
  exact ⟨⟨h.positive,signalRoom _ t,canRead _ _ h.limit y h.matchesAt,h.length,
    Nat.le_trans w big,Nat.le_trans r0 big,t,y⟩,
    kMono (Nat.add_le_add (Nat.le_trans hi b.left) (Nat.mul_le_mul c (Nat.le_of_succ_le r0)))⟩

theorem exactBatch {a : Data} {g : Bits} {i : Nat} (h : Valid a) (hi : i ≤ g.length)
    (v : Bits) (r : Bank) (coins : Bits) :
    run columnMachine (VM.pack (initialBank a g i v r)) coins =
      (true,VM.pack (arena (resultBatch a g i v ++ ([]::r)))) := by
  let s := bytes a g i v r
  have b := paid h hi v r
  have p := batchOk b.left b.right g v r
  exact timedDeviceRun p.sound chargeBatch.clock
    (Nat.le_trans (batchCode.paid.covers (cap s)) (chargeBatch.covers s)) coins
#print axioms paid
#print axioms exactBatch
end SatReview.Gen.Hist.VM.Mask
