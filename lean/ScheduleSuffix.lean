import ScheduleChunks
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
theorem dropCat (a z : Bits) (t : Nat) (h : t ≤ a.length) :
    (a++z).drop t = a.drop t ++ z := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    cases a with
    | nil => cases h
    | cons v a => exact ih a (Nat.le_of_succ_le_succ h)

theorem chunksTail (t n : Nat) (a z : Bits) (h : n*t ≤ a.length) :
    chunks t n (a++z) = chunks t n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_mul,Nat.add_comm] at h
    have u := Nat.le_trans (Nat.le_add_right _ _) h
    rw [chunks,chunks,cutPrefix u,dropCat _ _ _ u,ih _ (dropRoom _ _ _ h)]

theorem chunkFull (t n : Nat) (a : Bits) (h : n*t ≤ a.length) (i : Nat) (l : i < n) :
    ((a.drop (i*t)).take t).length = t := by
  have v := Nat.mul_le_mul_right t l
  rw [Nat.succ_mul] at v
  exact (splitTape _ _ (dropRoom _ _ _ (Nat.le_trans v h))).left

theorem partition (t n : Nat) (a z : Bits) (h : a.length = n*t) :
    chunks t n (a++z) = chunks t n a ∧ flatten (chunks t n (a++z)) = a ∧
    (a++z).drop (n*t) = z :=
  ⟨chunksTail _ _ _ _ (Nat.le_of_eq h.symm),
    (chunkPrefix _ _ _).trans (firstBits _ _ h),(tapeParts _ _ _ h).right⟩
#print axioms dropCat
#print axioms chunksTail
#print axioms chunkFull
#print axioms partition
end SatReview.Gen.Hist.VM.Schedule
