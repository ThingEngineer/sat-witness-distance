import PatchRate
namespace SatReview.Gen.Hist.VM.Patch
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem cutoff {n L : Nat} (g : CNF n)
    (a : Selector.choose L (putCNF g []) = true) : L ≤ n := by
  rw [chooseExact] at a
  let d := Walsh.dimension n g.length
  have h : Walsh.addressBits d L ≤ n := by
    cases Nat.lt_or_ge n (Walsh.addressBits d L) with
    | inr z => exact z
    | inl z => rw [voteNo L n g.length (Nat.not_le_of_gt z)] at a; cases a
  have s : L ≤ square L := by
    cases L with
    | zero => exact Nat.zero_le _
    | succ l =>
      have e := Nat.mul_le_mul_left (l+1) (Nat.succ_le_succ (Nat.zero_le l))
      rw [Nat.mul_one] at e
      exact e
  have e := Nat.mul_le_mul_right (square L)
    (Nat.le_trans (Walsh.widthPositive d) (Nat.le_add_right _ (Walsh.addressWidth d)))
  rw [Nat.one_mul] at e
  exact Nat.le_trans s (Nat.le_trans e (Nat.le_trans (Nat.le_succ _) h))

theorem solved {n : Nat} (g : CNF n) (w : Width g) (a : Has g) (L : Nat)
    (e : Selector.choose L (putCNF g []) = false) :
    ∃ y, Direct.report L (putCNF g []) = true::y ∧ eval (readBit y) g = true := by
  rw [Direct.report,if_neg (by rw [e]; decide)]
  cases r : Direct.recover (putCNF g []) [] with
  | miss z =>
    have p : [] = z := Direct.untouched _ _ _ r
    rw [← p] at r
    exact False.elim ((Direct.rejectIff _ _).mp r ⟨n,g,rfl,w,a⟩)
  | hit y =>
    have v := (Direct.greatest r).left
    have l : y.length = n := (Direct.inRange v).left.trans (leadingUnary n _)
    exact ⟨y,rfl,((onFormula g y [] l).mp ((satVerifierLaw _ _ _).mpr v)).right⟩
#print axioms cutoff
#print axioms solved
end SatReview.Gen.Hist.VM.Patch
