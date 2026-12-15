import KnowledgeVote
namespace SatReview.Gen.Hist.VM.Knowledge
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem reached {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (l : fitsAddress q g) (b : Bits) (e : coinBudget q m (instanceAt q g) ≤ b.length)
    (j : Nat) (a : j < stageCap q (instanceAt q g))
    (i : Nat) (r : Bank) (coins : Bits) :
    let base := instanceAt q g
    let d := atStage base (before q m base j b)
    let z := slice (blockWidthFor q m base) j b
    let A := stageCap q base
    let w := voteRecords q A m d z
    let k := sampleSize q A
    SatReview.run (Flow.program (machine (markMean q+1) (markScale q)))
      (VM.pack (arena (Knowledge.input d i w k r))) coins =
        (true,VM.pack (arena (Knowledge.output d i w k (Hist.vote q A m d z i) r))) := by
  let base := instanceAt q g
  let d := atStage base (before q m base j b)
  let t := blockWidthFor q m base
  let N := Walsh.dimension (n+1) g.length
  let w := Walsh.addressWidth N
  let p := sampleRoom g q m l b e j a
  have h : (slice t j b).length = t := (splitTape t _ (dropRoom _ _ b p.left)).left
  have f := Nat.le_trans p.right.right (Nat.le_of_eq h.symm)
  have z := (tabulated (Walsh.codeTable w (Walsh.codes w N)) N w).left
  exact Flow.execute (Knowledge.evaluate q (stageCap q base) m d (slice t j b) f i r
    (stageLayout (validBase g q m l).left (before q m base j b)) (Columns.tableAt N) (Tabulator.copies q) rfl z
      (Walsh.packedBits g N (Walsh.sideLength q))) coins
#print axioms reached
end SatReview.Gen.Hist.VM.Knowledge
