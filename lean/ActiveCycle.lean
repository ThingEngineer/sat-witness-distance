import ActiveRaw
namespace SatReview.Gen.Hist.VM.Active
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem cycleOk {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (l : fitsAddress q g) (v : HistoryState) (h : Legal (Replay.params g q v) g)
    (sh : shrinking q (instanceAt q g) v) (u : threshold (instanceAt q g) ≤ v.snd)
    (x j z s : Bits) (r : Bank)
    (e : stageBits q (stageCap q (instanceAt q g)) m (Replay.params g q v) ≤
      (z.take (blockWidthFor q m (instanceAt q g))).length) :
    let base := instanceAt q g
    let a : Head := ⟨x,putCNF g [],z,j⟩
    let t := blockWidthFor q m base
    RunsOn (Active.cycle q m) (Active.bank a t s v r)
      (Active.bank (replace a (z.drop t)) t s (chooseNext q m base v (z.take t)) r) := by
  let base := instanceAt q g
  let t := blockWidthFor q m base
  let a : Head := ⟨x,putCNF g [],z,j⟩
  let y := putCNF g []
  let f := y::historyBits v::r
  let d := Replay.params g q v
  have p := localRun (CopyOk y (historyBits v) r) (context a t s)
  have c : RunsOn (Active.query q m) (Forward.launch a t s v f)
      (dock (replace a (z.drop t)) t s
        (Query.answer q m base v (z.take t) (spare (Forward.saved d f)))) :=
    Forward.stageRun g q m v h sh l x j z s f
  have b : Query.answer q m base v (z.take t) (spare (Forward.saved d f)) =
      Query.output [] (voteRecords q (stageCap q base) m d (z.take t))
        (spare (Forward.saved d f)) := if_pos e
  rw [b] at c
  have o := localRun (postOk g q m v (z.take t) r l e u) (context (replace a (z.drop t)) t s)
  exact chain p (chain c o)
#print axioms cycleOk
end SatReview.Gen.Hist.VM.Active
