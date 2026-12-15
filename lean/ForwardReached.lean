import ForwardStage
namespace SatReview.Gen.Hist.VM.Forward
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem reached {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (width : Width g) (l : fitsAddress q g) (b : Bits) (e : coinBudget q m (instanceAt q g) ≤ b.length)
    (i : Nat) (a : i < stageCap q (instanceAt q g))
    (x j s : Bits) (r : Bank) (coins : Bits) :
    let base := instanceAt q g
    let v := before q m base i b
    let d := atStage base v
    let t := blockWidthFor q m base
    let h : Head := ⟨x,putCNF g [],b.drop (i*t),j⟩
    let u := slice t i b
    let records := voteRecords q (stageCap q base) m d u
    run (Forward.device q m) (pack (launch h t s v r)) coins =
      (true,pack (dock (replace h (Query.after t i b)) t s (Query.output [] records (spare (saved (Replay.params g q v) r))))) ∧
    ∀ k, voteFrom q (stageCap q base) d k records = Hist.vote q (stageCap q base) m d u k := by
  let base := instanceAt q g
  let t := blockWidthFor q m base
  let v := before q m base i b
  have p := sampleRoom g q m l b e i a
  have u : (slice t i b).length = t := (splitTape t _ (dropRoom _ _ b p.left)).left
  have f := Nat.le_trans p.right.right (Nat.le_of_eq u.symm)
  have legal : Legal (atStage base v) g := by
    have val := validBase g q m l
    cases Nat.le.dest (Nat.le_of_lt a) with
    | intro j eq =>
      have z := val.right.right
      rw [← eq] at z
      exact Complete.prefixLegal val.left val.right.left i j (startStage base) z (Complete.initialLegal g q width l)
        b (Nat.le_trans (Nat.le_add_right _ _) p.left)
  have z := Forward.stageExact g q m v legal p.right.left l x j (b.drop (i*t)) s r coins
  have o : Query.answer q m base v ((b.drop (i*t)).take t) (spare (saved (Replay.params g q v) r)) = Query.output []
      (voteRecords q (stageCap q base) m (atStage base v) (slice t i b)) (spare (saved (Replay.params g q v) r)) := if_pos f
  dsimp only at z
  rw [o] at z
  exact ⟨z,voteSaved _ _ _ _ _ f⟩

#print axioms reached
end SatReview.Gen.Hist.VM.Forward
