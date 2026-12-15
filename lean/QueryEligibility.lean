import QueryCanonical
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
theorem eligible {n : Nat} (g : CNF (n+1)) (w : Width g) (q : Chance) (m : Program)
    (l : fitsAddress q g) (code : Bits) (a : RowsIn) :
    rowsFor q m (putCNF g []) code = some a ↔
      ∃ v, historyBits v = code ∧ threshold (instanceAt q g) ≤ v.snd ∧
        a = compact (atStage (instanceAt q g) v) := by
  constructor
  · intro h
    cases e : decodeHistory code with
    | none =>
      have f : ∀ v, historyBits v ≠ code := by
        intro v z
        have t := (canonical code v).mpr z
        rw [e] at t
        cases t
      rw [malformedHistory q m _ code f] at h
      cases h
    | some v =>
      have k := (canonical code v).mp e
      rw [← k] at h
      cases Nat.lt_or_ge v.snd (threshold (instanceAt q g)) with
      | inl u => rw [inactiveSkip g q m l v u] at h; cases h
      | inr u =>
        rw [applyHistory g w q m l v u] at h
        exact ⟨v,k,u,(Option.some.inj h).symm⟩
  · intro z
    cases z with
    | intro v h => rw [← h.left,h.right.right,applyHistory g w q m l v h.right.left]
#print axioms eligible
end SatReview.Gen.Hist.VM.Query
