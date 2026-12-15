import ScheduleEmit
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
-- A history reached after i stages depends only on the first i*t bits.
theorem noLookahead (t i : Nat) (f : HistoryState → Bits → HistoryState)
    (x : HistoryState) (a z : Bits) (h : i*t ≤ a.length) :
    finishState t f i x (a++z) = finishState t f i x a := by
  rw [← playEq,← playEq,chunksTail _ _ _ _ h]

theorem resume (t i j : Nat) (f : HistoryState → Bits → HistoryState)
    (x : HistoryState) (a z : Bits) (h : i*t = a.length) :
    finishState t f (i+j) x (a++z) = finishState t f j (finishState t f i x a) z := by
  induction i generalizing x a with
  | zero =>
    rw [Nat.zero_mul] at h
    rw [Nat.zero_add,finishState]
    cases a with
    | nil => rfl
    | cons v a => cases h
  | succ i ih =>
    rw [Nat.succ_mul,Nat.add_comm (i*t)] at h
    have v := splitTape t a (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h))
    have u := congrArg List.length v.right
    rw [lenCat,v.left,← h] at u
    have e := Nat.le_of_eq h
    have l := Nat.le_trans (Nat.le_add_right _ _) e
    rw [Nat.succ_add,finishState,cutPrefix l,dropCat _ _ _ l]
    exact ih _ _ (Rank.cancelEq u.symm)

theorem savedPrefix (ops : Code) (x : Bits) (t i : Nat) (w a z : Bits) (h : i*t ≤ a.length) :
    recorded ops x t i (a++z) w = recorded ops x t i a w := by
  induction i generalizing w a with
  | zero => rfl
  | succ i ih =>
    rw [Nat.succ_mul,Nat.add_comm (i*t)] at h
    have l := Nat.le_trans (Nat.le_add_right _ _) h
    rw [recorded,recorded,cutPrefix l,dropCat _ _ _ l]
    exact ih _ _ (dropRoom _ _ _ h)
#print axioms noLookahead
#print axioms resume
#print axioms savedPrefix
end SatReview.Gen.Hist.VM.Schedule
