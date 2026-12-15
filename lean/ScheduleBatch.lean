import ScheduleSamples
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
-- At a reached stage, the existing batch program consumes only the sample
-- prefix. Its answer frames determine every mathematical vote on this block.
theorem scheduledBatch {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (l : fitsAddress q g) (b : Bits) (e : coinBudget q m (instanceAt q g) ≤ b.length)
    (i : Nat) (a : i < stageCap q (instanceAt q g)) (r : Bank) :
    let base := instanceAt q g
    let t := blockWidthFor q m base
    let d := atStage base (before q m base i b)
    let A := stageCap q base
    let stage := (b.drop (i*t)).take t
    let cost := stageBits q A m d
    stage.length = t ∧ (stage.drop cost).length + cost = t ∧
      Route (batchCode m.code)
        (batchState 0 (restrictedPacket d) stage (queryTape m d) (sampleSize q A) [] r)
        (batchTime (restrictedPacket d).length (queryTape m d) (sampleSize q A))
        (batchState (batchCode m.code).length (restrictedPacket d) (stage.drop cost)
          (queryTape m d) 0 (voteRecords q A m d stage) r) ∧
      ∀ j, voteFrom q A d j (voteRecords q A m d stage) = vote q A m d stage j := by
  dsimp only
  have v := sampleRoom g q m l b e i a
  have h := (splitTape _ _ (dropRoom _ _ b v.left)).left
  have f := Nat.le_trans v.right.right (Nat.le_of_eq h.symm)
  refine ⟨h,?_,voteCalls _ _ _ _ _ r f,voteSaved _ _ _ _ _ f⟩
  have z := splitTape _ _ f
  have len := congrArg List.length z.right
  rw [lenCat,z.left,Nat.add_comm] at len
  exact len.trans h
#print axioms scheduledBatch
end SatReview.Gen.Hist.VM.Schedule
