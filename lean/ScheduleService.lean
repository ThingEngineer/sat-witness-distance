import ScheduleSuffix
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
-- The client consumes one block from register 5. It can use the registers
-- following the dimensions. It must preserve the pending count and tape.
def process (P : Listing) := cycle (connect splitCode P)
def serviceTime (t d n : Nat) := loopCost (splitTime t+d) n

variable {α : Type}

def play (step : α → Bits → α) : Bank → α → α
  | [],x => x
  | b::bs,x => play step bs (step x b)

def Service (P : Listing) (h : Head) (t d : Nat) (store : α → Bank)
    (step : α → Bits → α) (I : Nat → α → Prop) :=
  ∀ k x (b : Bits), I (k+1) x → ∀ s : Bits,
    Runs P (slot (replace h (b.drop t)) (tally t) (b.take t) (counter k s) (store x)) d
      (mem (replace h (b.drop t)) t 0 (counter k s) (store (step x (b.take t)))) ∧
    I k (step x (b.take t))

theorem processRun {h : Head} {P : Listing} {t d : Nat} {store : α → Bank}
    {step : α → Bits → α} {I : Nat → α → Prop}
    (a : Service P h t d store step I) (n : Nat) (x : α) (b s : Bits) (i : I n x) :
    Runs (process P) (mem (replace h b) t 0 (counter n s) (store x)) (serviceTime t d n)
      (mem (replace h (b.drop (n*t))) t 0 s (store (play step (chunks t n b) x))) ∧
    I 0 (play step (chunks t n b) x) := by
  induction n generalizing b x with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨cycleEnd _ _ _ _ _ _,i⟩
  | succ n ih =>
    have f := a n x b i s
    have u := ih (step x (b.take t)) (b.drop t) f.right
    have v := (splitRun (replace h b) (counter n s) (store x) t).thenRun f.left
    have z := u.left
    rw [dropAfter,Nat.add_comm t] at z
    rw [Nat.succ_mul,chunks,play,serviceTime,loopTick]
    exact ⟨cycleStep v z,u.right⟩
#print axioms processRun
end SatReview.Gen.Hist.VM.Schedule
