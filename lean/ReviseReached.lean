import ReviseStage
namespace SatReview.Gen.Hist.VM.Revise
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem reached {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (l : fitsAddress q g) (b : Bits) (e : coinBudget q m (instanceAt q g) ≤ b.length)
    (j : Nat) (a : j < stageCap q (instanceAt q g))
    (u : threshold (instanceAt q g) ≤ (before q m (instanceAt q g) j b).snd)
    (r : Bank) (coins : Bits) :
    let base := instanceAt q g
    let v := before q m base j b
    let z := slice (blockWidthFor q m base) j b
    SatReview.run (Flow.program (stage (markMean q+1) (markScale q)))
      (VM.pack (arena (entry (Revise.source q m base v z) v r))) coins =
        (true,VM.pack (arena (Revise.output (chooseNext q m base v z) r))) := by
  let base := instanceAt q g
  let v := before q m base j b
  let t := blockWidthFor q m base
  let N := Walsh.dimension (n+1) g.length
  let w := Walsh.addressWidth N
  let p := sampleRoom g q m l b e j a
  have h : (slice t j b).length = t := (splitTape t _ (dropRoom _ _ b p.left)).left
  have f := Nat.le_trans p.right.right (Nat.le_of_eq h.symm)
  have z := (tabulated (Walsh.codeTable w (Walsh.codes w N)) N w).left
  exact Flow.execute (stageOk q m base v (slice t j b) f
    (stageLayout (validBase g q m l).left (before q m base j b)) (Columns.tableAt N) (Tabulator.copies q) rfl z
      (Walsh.packedBits g N (Walsh.sideLength q)) r u) coins
#print axioms reached
end SatReview.Gen.Hist.VM.Revise
