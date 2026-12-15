import QueryDispatch
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
theorem submitReached {n : Nat} (g : CNF (n+1)) (w : Width g) (q : Chance) (m : Program)
    (l : fitsAddress q g) (b : Bits) (e : coinBudget q m (instanceAt q g) ≤ b.length)
    (i : Nat) (a : i < stageCap q (instanceAt q g))
    (live : threshold (instanceAt q g) ≤ (before q m (instanceAt q g) i b).snd)
    (x j s : Bits) (r : Bank) (coins : Bits) :
    let base := instanceAt q g
    let v := before q m base i b
    let d := atStage base v
    let t := blockWidthFor q m base
    let h : Head := ⟨x,putCNF g [],after t i b,j⟩
    let u := slice t i b
    let records := voteRecords q (stageCap q base) m d u
    (historyBits v).length ≤ storage (votingScale q base) ∧
    submit q m h s (historyBits v) u r coins =
      some (true,pack (dock h t s (output [] records r))) ∧
    ∀ k, voteFrom q (stageCap q base) d k records = Hist.vote q (stageCap q base) m d u k := by
  let base := instanceAt q g
  let t := blockWidthFor q m base
  let v := before q m base i b
  have p := sampleRoom g q m l b e i a
  have u : (slice t i b).length = t := (splitTape t _ (dropRoom _ _ b p.left)).left
  have f := Nat.le_trans p.right.right (Nat.le_of_eq u.symm)
  have z := submitExact g w q m l v p.right.left live x j (after t i b) s
    (slice t i b) r (Nat.le_of_eq u) coins
  have o : answer q m base v (slice t i b) r = output []
      (voteRecords q (stageCap q base) m (atStage base v) (slice t i b)) r := if_pos f
  dsimp only at z
  rw [o] at z
  exact ⟨reachedSize g q m l b e i a,z,voteSaved _ _ _ _ _ f⟩
#print axioms submitReached
end SatReview.Gen.Hist.VM.Query
