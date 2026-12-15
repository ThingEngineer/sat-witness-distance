import QuotasMachine
namespace SatReview.Gen.Hist.VM.Quotas
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def machine (q : Chance) (m : Program) := writer (getSample q m) (getAmount q m)
  (getAddr (Schedule.params q m))
def head {e : Nat} (g : CNF (e+1)) (v : HistoryState) (x j : Bits) : Head :=
  ⟨x,putCNF g [],historyBits v,j⟩
theorem generated {e : Nat} (g : CNF (e+1)) (q : Chance) (m : Program) (v : HistoryState)
    (x j : Bits) (r : Bank) :
    Executes (machine q m) (Quotas.input (Quotas.head g v x j) r)
      (Quotas.output (Quotas.head g v x j) (sampleSize q (stageCap q (instanceAt q g)))
        (Ballot.margin (Replay.params g q v)) (instanceAt q g).r r) := by
  have u := exactSize g q m v
  rw [← u.left,← u.right,← Query.addressExact g q m]
  exact written (getSample q m) (getAmount q m) (getAddr (Schedule.params q m))
    (Quotas.head g v x j) v r rfl
theorem exactCounters {e : Nat} (g : CNF (e+1)) (q : Chance) (m : Program) (v : HistoryState)
    (x j : Bits) (r : Bank) (coins : Bits) :
    run (Flow.program (machine q m)) (VM.pack (arena (Quotas.input (Quotas.head g v x j) r))) coins =
      (true,VM.pack (arena (Quotas.output (Quotas.head g v x j)
        (sampleSize q (stageCap q (instanceAt q g))) (Ballot.margin (Replay.params g q v))
        (instanceAt q g).r r))) :=
  Flow.execute (generated g q m v x j r) coins
#print axioms generated
#print axioms exactCounters
end SatReview.Gen.Hist.VM.Quotas
