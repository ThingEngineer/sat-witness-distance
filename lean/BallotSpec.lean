import CompleteReached
namespace SatReview.Gen.Hist.VM.Ballot
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def guess (a : Env) (c : Nat) (x : Wire) :=
  if x.id = 0 then a 0 else if x.id < c then !(a 0) else a x.id
def pattern (a : Env) (c : Nat) : Bus → Bits
  | [] => [false]
  | x::xs => true::x.plain::guess a c x::pattern a c xs
def loss (p v b : Bool) := if p then 1 else 2*bit (xor2 b v)
theorem slot (a : Env) (c : Nat) (x : Wire) (b : Bool) :
    slotLoss a c b x = loss x.plain (guess a c x) b := by
  unfold slotLoss loss guess
  cases x.plain
  · rw [if_neg (by decide : ¬ false = true),if_neg (by decide : ¬ false = true)]
    cases Nat.decEq x.id 0 with
    | isTrue e => rw [if_pos e,if_pos e]
    | isFalse e =>
      rw [if_neg e,if_neg e]
      cases Nat.lt_or_ge x.id c with
      | inl h => rw [if_pos h,if_pos h]
      | inr h => rw [if_neg (fun b => Nat.not_le_of_gt b h),if_neg (fun b => Nat.not_le_of_gt b h)]
  · rfl
def firstBit (u : Bits) := readBit u 0
def total (a : Env) (c : Nat) : Bus → Bits → Nat → Nat
  | [],_,s => s
  | x::xs,u,s => total a c xs (u.drop 1) (s + slotLoss a c (firstBit u) x)
theorem readTail (u : Bits) (j : Nat) : readBit (u.drop 1) j = readBit u (j+1) := by
  cases u <;> rfl
theorem agrees (a : Env) (c : Nat) (xs : Bus) (u : Bits) (s j : Nat) (z : Env)
    (h : ∀ i, i < xs.length → z (j+i) = readBit u i) :
    total a c xs u s = Hist.stream a c z j xs s := by
  induction xs generalizing j u s with
  | nil => rfl
  | cons x xs ih =>
    have e : z j = readBit u 0 := h 0 (Nat.succ_pos _)
    rw [total,Hist.stream,e]
    apply ih
    intro i hi
    rw [readTail,Nat.add_right_comm,Nat.add_assoc j i 1]
    exact h (i+1) (Nat.succ_lt_succ hi)
#print axioms slot
#print axioms readTail
#print axioms agrees
end SatReview.Gen.Hist.VM.Ballot
