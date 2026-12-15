import HarvestPrepare
namespace SatReview.Gen.Hist.VM.Harvest
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem small {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (l : fitsAddress q g) (b : Bits)
    (u : coinBudget q m (instanceAt q g) ≤ b.length) :
    let d := instanceAt q g
    let a := SearchRanks.last q m d b
    a.limit < threshold a := by
  let d := instanceAt q g
  have v := validBase g q m l
  have t := prefixBudget v.left v.right.left (stageCap q d) 0 (startStage d) v.right.right b u
  cases Nat.lt_or_ge (lastVote q (blockWidthFor q m d) m d b).snd (threshold d) with
  | inl a => exact a
  | inr z => exact False.elim (Nat.ne_of_lt (mapsFit t.left) (t.right z))
def machine (q : Chance) (m : Program) :=
  Flow.join (Harvest.prepare (Active.period q m)) Harvest.finish
theorem localOk {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (h : Width g) (l : fitsAddress q g) (b : Bits)
    (u : coinBudget q m (instanceAt q g) ≤ b.length) (r : Bank) :
    let d := instanceAt q g
    Executes (machine q m) (pre (putCNF g []) (lastVote q (blockWidthFor q m d) m d b) r)
      (Harvest.output (SearchRanks.word (votedWitness q m d g b)) r) :=
  Flow.link (prepareOk g q m _ r) (finishOk (SearchRanks.last q m (instanceAt q g) b) g
    (SearchRanks.legal g q m h l b u) (small g q m l b u) r)
#print axioms small
#print axioms localOk
end SatReview.Gen.Hist.VM.Harvest
