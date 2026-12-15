import ScheduleReach
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
-- Taking an inner window cannot see past the containing stage.
theorem innerWindow (b : Bits) (i w t : Nat) (h : i+w ≤ t) :
    ((b.take t).drop i).take w = (b.drop i).take w := by
  induction i generalizing t b with
  | zero =>
    rw [Nat.zero_add] at h
    induction w generalizing t b with
    | zero => rfl
    | succ w ih =>
      cases t with
      | zero => cases h
      | succ t =>
        cases b with
        | nil => rfl
        | cons v b => exact congrArg (List.cons v) (ih b t (Nat.le_of_succ_le_succ h))
  | succ i ih =>
    rw [Nat.succ_add] at h
    cases t with
    | zero => cases h
    | succ t =>
      cases b with
      | nil => rfl
      | cons v b => exact ih b t (Nat.le_of_succ_le_succ h)

theorem sampleOffset (b : Bits) (i t k n w : Nat) (l : i*t+t ≤ b.length)
    (fit : n*w ≤ t) (a : k < n) :
    let stage := (b.drop (i*t)).take t
    let slotBits := (b.drop (i*t+k*w)).take w
    (chunks w n stage).get? k = some slotBits ∧ slotBits.length = w ∧
      i*t+k*w+w ≤ (i+1)*t := by
  have z := Nat.mul_le_mul_right w a
  rw [Nat.succ_mul] at z
  have v := Nat.le_trans z fit
  have u := Nat.add_le_add_left v (i*t)
  rw [← Nat.add_assoc] at u
  have e := (splitTape w _ (dropRoom _ _ b (Nat.le_trans u l))).left
  refine ⟨?_,e,?_⟩
  · dsimp only
    rw [chunkAt _ _ _ _ a,innerWindow _ _ _ _ v,dropAfter]
  · rw [Nat.succ_mul]
    exact u
#print axioms innerWindow
#print axioms sampleOffset
end SatReview.Gen.Hist.VM.Schedule
