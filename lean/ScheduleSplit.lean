import SchedulePrepare
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
-- Move at most t bits from register 2 to 5 in their original order.
-- At end of input continue counting without inventing a coin.
def splitCode : Listing :=
  [.take 4 5 1 1,.put 5 false 2,.take 2 0 3 4,.put 6 false 0,.put 6 true 0,
   .take 5 7 6 6,.put 4 false 5,.take 6 10 8 9,.put 5 false 7,.put 5 true 7]

def replace (h : Head) (b : Bits) : Head := {h with tape := b}

def part (h : Head) (u : Bits) (t k : Nat) (v s : Bits) (r : Bank) :=
  regs (replace h u) (tally t) (tally k) v s r

variable (h : Head) (s : Bits) (r : Bank)

theorem forward (t k : Nat) (u v : Bits) :
    Route splitCode ⟨0,part h u t k v s r⟩ (4*t+1)
      ⟨5,part h (u.drop t) 0 (t+k) (rev (u.take t) v) s r⟩ := by
  have a : At splitCode 0 (.take 4 5 1 1) := rfl
  induction t generalizing k u v with
  | zero =>
    rw [Nat.zero_add k]
    exact pull4 a _ _ _ _ [] _
  | succ t ih =>
    rw [Nat.mul_succ,Nat.add_comm (4*t),Nat.add_assoc,Nat.succ_add t k]
    have e := pull4 a h.x h.y u h.level (tally (t+1)) (tally k::v::s::r)
    have l := (e.join (push5 (show At splitCode 1 (.put 5 false 2) from rfl) _ _ _ _ _ _ _)).join
      (take2 (show At splitCode 2 (.take 2 0 3 4) from rfl) _ _ u _)
    cases u with
    | nil =>
      have z := (l.weaken (show 3 ≤ 4 by decide)).join (ih (k+1) [] v)
      cases t <;> exact z
    | cons b u =>
      cases b with
      | false => exact (l.join (push6 (show At splitCode 3 (.put 6 false 0) from rfl)
          _ _ _ _ _ _ _ _)).join (ih (k+1) u (false::v))
      | true => exact (l.join (push6 (show At splitCode 4 (.put 6 true 0) from rfl)
          _ _ _ _ _ _ _ _)).join (ih (k+1) u (true::v))
#print axioms forward
end SatReview.Gen.Hist.VM.Schedule
