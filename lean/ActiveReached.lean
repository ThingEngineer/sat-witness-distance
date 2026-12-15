import ActiveCycle
namespace SatReview.Gen.Hist.VM.Active
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem reached {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (width : Width g) (l : fitsAddress q g) (b : Bits) (e : coinBudget q m (instanceAt q g) ≤ b.length)
    (i : Nat) (a : i < stageCap q (instanceAt q g))
    (u : threshold (instanceAt q g) ≤ (before q m (instanceAt q g) i b).snd)
    (x j s : Bits) (r : Bank) :
    let base := instanceAt q g
    let v := before q m base i b
    let t := blockWidthFor q m base
    let h : Head := ⟨x,putCNF g [],b.drop (i*t),j⟩
    let part := slice t i b
    RunsOn (Active.cycle q m) (Active.bank h t s v r)
      (Active.bank (replace h (Query.after t i b)) t s (chooseNext q m base v part) r) := by
  let base := instanceAt q g
  let t := blockWidthFor q m base
  let v := before q m base i b
  have p := sampleRoom g q m l b e i a
  have us : (slice t i b).length = t := (splitTape t _ (dropRoom _ _ b p.left)).left
  have f := Nat.le_trans p.right.right (Nat.le_of_eq us.symm)
  have legal : Legal (atStage base v) g := by
    have val := validBase g q m l
    cases Nat.le.dest (Nat.le_of_lt a) with
    | intro j eq =>
      have z := val.right.right
      rw [← eq] at z
      exact Complete.prefixLegal val.left val.right.left i j (startStage base) z (Complete.initialLegal g q width l)
        b (Nat.le_trans (Nat.le_add_right _ _) p.left)
  exact cycleOk g q m l v legal p.right.left u x j (b.drop (i*t)) s r f
#print axioms reached
end SatReview.Gen.Hist.VM.Active
