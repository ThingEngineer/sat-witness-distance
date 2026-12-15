import QueryLaunch
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
theorem scheduled {n : Nat} (g : CNF (n+1)) (w : Width g) (q : Chance) (m : Program)
    (l : fitsAddress q g) (b : Bits) (e : coinBudget q m (instanceAt q g) ≤ b.length)
    (i : Nat) (a : i < stageCap q (instanceAt q g))
    (live : threshold (instanceAt q g) ≤ (before q m (instanceAt q g) i b).snd)
    (x j s : Bits) (r : Bank) (coins : Bits) :
    let base := instanceAt q g
    let v := before q m base i b
    let d := atStage base v
    let t := blockWidthFor q m base
    let h : Head := ⟨x,putCNF g [],b.drop (i*t),j⟩
    let u := slice t i b
    let records := voteRecords q (stageCap q base) m d u
    let tail := historyBits v::r
    (historyBits v).length ≤ storage (votingScale q base) ∧
    (∃ k, k ≤ (frontClock q m).bound (pack (initial h t s blank [] tail)).length ∧
      launch q m h s (historyBits v) r coins = some (k,true,
        pack (dock (replace h (after t i b)) t s (output [] records tail)))) ∧
    ∀ k, voteFrom q (stageCap q base) d k records = Hist.vote q (stageCap q base) m d u k := by
  let base := instanceAt q g
  let t := blockWidthFor q m base
  let v := before q m base i b
  have p := sampleRoom g q m l b e i a
  have u : (slice t i b).length = t := (splitTape t _ (dropRoom _ _ b p.left)).left
  have f := Nat.le_trans p.right.right (Nat.le_of_eq u.symm)
  have z := launchExact g w q m l v p.right.left live x j (b.drop (i*t)) s r coins
  have o : answer q m base v ((b.drop (i*t)).take t) (historyBits v::r) = output []
      (voteRecords q (stageCap q base) m (atStage base v) (slice t i b)) (historyBits v::r) := if_pos f
  dsimp only at z
  rw [o] at z
  exact ⟨reachedSize g q m l b e i a,z,voteSaved _ _ _ _ _ f⟩
#print axioms scheduled
end SatReview.Gen.Hist.VM.Query
