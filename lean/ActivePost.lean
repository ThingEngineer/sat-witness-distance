import ActivePrepare
namespace SatReview.Gen.Hist.VM.Active
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def desk (y : Bits) (v : HistoryState) (r : Bank) := CopyInput y (historyBits v) r
def post (q : Chance) (m : Program) :=
  Flow.join (Active.prepare q m) (Flow.join (Revise.stage (markMean q+1) (markScale q)) Return)
theorem postOk {e : Nat} (g : CNF (e+1)) (q : Chance) (m : Program) (v : HistoryState)
    (bits : Bits) (r : Bank) (l : fitsAddress q g)
    (h : stageBits q (stageCap q (instanceAt q g)) m (Replay.params g q v) ≤ bits.length)
    (u : threshold (instanceAt q g) ≤ v.snd) :
    let base := instanceAt q g
    let s := Revise.source q m base v bits
    Executes (post q m) (Active.init s (putCNF g []) v r)
      (desk (putCNF g []) (chooseNext q m base v bits) r) := by
  let base := instanceAt q g
  let s := Revise.source q m base v bits
  let N := Walsh.dimension (e+1) g.length
  let w := Walsh.addressWidth N
  let y := putCNF g []
  have z := (tabulated (Walsh.codeTable w (Walsh.codes w N)) N w).left
  have a := Revise.stageOk q m base v bits h
    (stageLayout (validBase g q m l).left v) (Columns.tableAt N) (Tabulator.copies q) rfl z
    (Walsh.packedBits g N (Walsh.sideLength q)) (saved y r) u
  exact Flow.link (prepareOk g q m v s.records r) (Flow.link a
    (ReturnOk (historyBits (chooseNext q m base v bits)) y r))
#print axioms postOk
end SatReview.Gen.Hist.VM.Active
