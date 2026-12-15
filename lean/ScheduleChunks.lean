import ScheduleBlock
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
-- Chronological blocks. A short tape gives a short final nonempty block
-- and empty later blocks. A zero allowance still gives n blocks.
def chunks (t : Nat) : Nat → Bits → Bank
  | 0,_ => []
  | n+1,b => b.take t :: chunks t n (b.drop t)

def flatten : Bank → Bits
  | [] => []
  | x::xs => x++flatten xs

theorem chunkCount (t n : Nat) (b : Bits) : (chunks t n b).length = n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih _)

theorem chunkAt (t n : Nat) (b : Bits) (i : Nat) (l : i < n) :
    (chunks t n b).get? i = some ((b.drop (i*t)).take t) := by
  induction n generalizing b i with
  | zero => cases l
  | succ n ih =>
    cases i with
    | zero => rw [Nat.zero_mul]; rfl
    | succ i =>
      have h := ih (b.drop t) i (Nat.lt_of_succ_lt_succ l)
      rw [dropAfter,Nat.add_comm t,← Nat.succ_mul] at h
      exact h

theorem takeJoin (t k : Nat) (b : Bits) :
    b.take t ++ (b.drop t).take k = b.take (t+k) := by
  induction t generalizing b with
  | zero => rw [Nat.zero_add]; rfl
  | succ t ih =>
    rw [Nat.succ_add]
    cases b with
    | nil => cases k <;> rfl
    | cons v b => exact congrArg (List.cons v) (ih b)

theorem chunkPrefix (t n : Nat) (b : Bits) :
    flatten (chunks t n b) = b.take (n*t) := by
  induction n generalizing b with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    rw [chunks,flatten,ih,takeJoin,Nat.add_comm t,← Nat.succ_mul]

theorem chunkRebuild (t n : Nat) (b : Bits) :
    flatten (chunks t n b) ++ b.drop (n*t) = b := by
  rw [chunkPrefix]
  generalize n*t = k
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    cases b with
    | nil => rfl
    | cons v b => exact congrArg (List.cons v) (ih b)
#print axioms chunkCount
#print axioms chunkAt
#print axioms takeJoin
#print axioms chunkPrefix
#print axioms chunkRebuild
end SatReview.Gen.Hist.VM.Schedule
