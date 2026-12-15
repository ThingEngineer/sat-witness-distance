import QueryAnswers
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
def slice (t i : Nat) (b : Bits) := (b.drop (i*t)).take t
def after (t i : Nat) (b : Bits) := (b.drop (i*t)).drop t

theorem atBlock {n : Nat} (g : CNF (n+1)) (w : Width g) (q : Chance) (m : Program)
    (l : fitsAddress q g) (b : Bits) (e : coinBudget q m (instanceAt q g) ≤ b.length)
    (i : Nat) (a : i < stageCap q (instanceAt q g))
    (x j s : Bits) (r : Bank) :
    let base := instanceAt q g
    let v := before q m base i b
    let d := atStage base v
    let t := blockWidthFor q m base
    let h : Head := ⟨x,putCNF g [],after t i b,j⟩
    let u := slice t i b
    let records := voteRecords q (stageCap q base) m d u
    fromPacket q h.y v = some (generate d) ∧
    Runs (stageCode q m) (initial h t s (generate d) u r)
      (stageTime (config q m) (restrictedPacket d).length base.n t)
      (dock h t s (output [] records r)) ∧
    ∀ k, voteFrom q (stageCap q base) d k records = Hist.vote q (stageCap q base) m d u k := by
  let base := instanceAt q g
  let t := blockWidthFor q m base
  let v := before q m base i b
  let h : Head := ⟨x,putCNF g [],after t i b,j⟩
  have c : (counts h.y).fst = base.n := congrArg Prod.fst (countExact g)
  have z := stageExact q m base v h t s (slice t i b) r c
  have p := sampleRoom g q m l b e i a
  have u : (slice t i b).length = t := (splitTape t _ (dropRoom _ _ b p.left)).left
  have f := Nat.le_trans p.right.right (Nat.le_of_eq u.symm)
  dsimp only at z
  have o : answer q m base v (slice t i b) r = output []
      (voteRecords q (stageCap q base) m (atStage base v) (slice t i b)) r := if_pos f
  rw [u,o] at z
  exact ⟨(fromExact g w q v).trans (congrArg some (generated _).symm),z,voteSaved _ _ _ _ _ f⟩
#print axioms atBlock
end SatReview.Gen.Hist.VM.Query
