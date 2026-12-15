import QueryRefusal
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
theorem canonical (b : Bits) (v : HistoryState) : decodeHistory b = some v ↔ historyBits v = b := by
  constructor
  · intro h
    unfold decodeHistory at h
    dsimp only at h
    cases e : scanList getMap (numberAt b).snd.length (numberAt b).snd with
    | none => rw [e] at h; cases h
    | some pair =>
      cases pair with
      | mk ms z =>
        rw [e] at h
        cases z with
        | cons => cases h
        | nil =>
          dsimp only at h
          cases decEq (historyBits (ms,(numberAt b).fst)) b with
          | isTrue a =>
            rw [if_pos a] at h
            cases h
            exact a
          | isFalse a =>
            rw [if_neg a] at h
            cases h
  · intro h
    rw [← h,roundtrip]

theorem malformedHistory (q : Chance) (m : Program) (y code : Bits)
    (h : ∀ v, historyBits v ≠ code) : rowsFor q m y code = none := by
  have z : decodeHistory code = none := by
    cases e : decodeHistory code with
    | none => rfl
    | some v => exact False.elim (h v ((canonical code v).mp e))
  cases e : Selector.choose (Walsh.sideLength q) y with
  | false => exact directSkip q m y code e
  | true => rw [rowsFor,e,if_pos rfl,z]
#print axioms canonical
#print axioms malformedHistory
end SatReview.Gen.Hist.VM.Query
