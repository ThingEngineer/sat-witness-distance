import GuardedMachine
namespace SatReview.Gen.Hist.VM.Guarded
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem reached {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (width : Width g) (l : fitsAddress q g) (b : Bits) (e : coinBudget q m (instanceAt q g) ≤ b.length)
    (i : Nat) (a : i < stageCap q (instanceAt q g))
    (x j s : Bits) (r : Bank) :
    let base := instanceAt q g
    let v := before q m base i b
    let t := blockWidthFor q m base
    let h : Head := ⟨x,putCNF g [],b.drop (i*t),j⟩
    let part := slice t i b
    Executes (machine q m) (Active.bank h t s v r)
      (Active.bank (replace h (Query.after t i b)) t s (chooseNext q m base v part) r) := by
  let t := blockWidthFor q m (instanceAt q g)
  exact step g q m _ x j (b.drop (i*t)) s r
    (fun u => Active.reached g q m width l b e i a u x j s r)
#print axioms reached
end SatReview.Gen.Hist.VM.Guarded
