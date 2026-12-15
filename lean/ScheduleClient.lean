import ScheduleExact
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
-- Client storage starts after the three read-only dimension registers.
-- The first step can recognize the empty initial state and initialize
-- the history. The scheduler owns the branch and all block boundaries.
structure Client where
  extra : Nat
  update : Bits → Bank → Bits → Bank
  output : Bits → Bank → Option Bits
  safe : Bits → Nat → Bank → Prop
  body : Listing
  cleanup : Listing
  perStep : Clock
  exitTime : Clock

def result : Option Bits → Bits → Reply
  | none,z => .miss z
  | some w,_ => .hit w

def seed (C : Client) := zeros C.extra
def state (C : Client) (p : Params) (y b : Bits) :=
  play (C.update y) (sequence p y b) (seed C)
def answer (C : Client) (p : Params) : RecoveryFn :=
  fun _ _ y b => result (C.output y (state C p y b)) (b.drop (total p y))

def online (C : Client) (p : Params) := connect (setup p) (process C.body)
def branch (C : Client) (p : Params) := connect (online C p) C.cleanup

def ReadyFor (c : Clock) (L : Nat) (x y b : Bits) (j : Nat) :=
  Selector.choose L y = true ∧ j ≤ leading x ∧ y.length ≤ packetClock.bound x.length ∧
    b.length ≤ c.bound x.length

def ClientRuns (C : Client) (p : Params) (c : Clock) (L : Nat) :=
  ∀ x y b j, ReadyFor c L x y b j →
    C.safe y (rounds p y) (seed C) ∧
    Service C.body (packet x y b j) (allot p y) (C.perStep.bound x.length)
      (inputs y) (C.update y) (C.safe y) ∧
    ∀ u z, C.safe y 0 u → z.length ≤ b.length →
      Route C.cleanup ⟨0,mem (packet x y z j) (allot p y) 0 [] (inputs y u)⟩
        (C.exitTime.bound x.length)
        (trialReturn C.cleanup (C.extra+6) j x (result (C.output y u) z))

theorem tapeLaw (C : Client) (p : Params) (x : Bits) (j : Nat) (y b z : Bits)
    (h : answer C p x j y b = .miss z) : b.drop (total p y) = z := by
  unfold answer at h
  cases e : C.output y (state C p y b) <;> rw [e] at h <;> cases h
  rfl
#print axioms tapeLaw
end SatReview.Gen.Hist.VM.Schedule
