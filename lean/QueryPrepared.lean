import QueryEligibility
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
-- A generated request determines the complete pre-call local bank,
-- even when the caller has not supplied a parsed history or any query parameters.
theorem handoff {n : Nat} (g : CNF (n+1)) (w : Width g) (q : Chance) (m : Program)
    (l : fitsAddress q g) (code : Bits) (a : RowsIn)
    (h : rowsFor q m (putCNF g []) code = some a) (b : Bits) (r : Bank) :
    let base := instanceAt q g
    ∃ v, historyBits v = code ∧ threshold base ≤ v.snd ∧
      let d := atStage base v
      let x := restrictedPacket d
      Runs (connect unpackRows (prepareRows (config q m))) (start a b base.n r)
        (expansionTime x.length + prepTime (config q m) x.length base.n)
        (batchState 0 x b (queryTape m d) (sampleSize q (stageCap q base)) [] (tally base.n::r)).data := by
  cases (eligible g w q m l code a).mp h with
  | intro v u =>
    refine ⟨v,u.left,u.right.left,?_⟩
    rw [u.right.right]
    exact compactEntry q m (instanceAt q g) v b r
#print axioms handoff
end SatReview.Gen.Hist.VM.Query
