import ReplayTape
namespace SatReview.Gen.Hist.VM.Replay
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {e : Nat}
def params (g : CNF (e+1)) (q : Chance) (v : HistoryState) := atStage (instanceAt q g) v
def start (g : CNF (e+1)) (q : Chance) (v : HistoryState) (r : Bank) :=
  let d := params g q v
  Series.input (job d) (prefixTape d) (putCNF g []) r
def finish (g : CNF (e+1)) (q : Chance) (v : HistoryState) (r : Bank) :=
  let d := params g q v
  Series.output (job d) (prefixTape d) (putCNF g []) r
theorem validJob (g : CNF (e+1)) (q : Chance) (v : HistoryState)
    (h : Legal (params g q v) g) :
    Series.Valid (job (params g q v)) (prefixTape (params g q v)) g (Walsh.sideLength q) :=
  ⟨before _,Nat.le_of_eq (Walsh.packedBits g (Walsh.dimension (e+1) g.length) (Walsh.sideLength q)),Nat.le_of_lt h.room,tables h.maps⟩

theorem sourceBound (g : CNF (e+1)) (q : Chance) (v : HistoryState) (r : Bank) :
    (putCNF g []).length ≤ Flow.mass (start g q v r) := by
  apply Flow.field
  exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))

theorem keySize (g : CNF (e+1)) (q : Chance) (m : Program) (v : HistoryState)
    (sh : shrinking q (instanceAt q g) v) {s : Nat} (l : (putCNF g []).length ≤ s) :
    (ownerBits (owners (params g q v))).length ≤ (sourceFee q m).clock.bound s := by
  let a := params g q v
  have h := Nat.le_trans (smaller a []) (sourcePaid g q m v sh [] l (Nat.zero_le _))
  exact Nat.le_trans (bareBounds (Forge.signs (record a).rows) (ownerBits (owners a)) []).right h
#print axioms validJob
#print axioms sourceBound
#print axioms keySize
end SatReview.Gen.Hist.VM.Replay
