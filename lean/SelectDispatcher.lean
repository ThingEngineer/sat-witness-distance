import SelectRoute
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
open Iso.Budget
def dispatch (L : Nat) (D V : Listing) := connect (selector L) (splitCode D V)

def pickFn (L : Nat) (f g : RecoveryFn) : RecoveryFn :=
  fun x j y b => if choose L y then g x j y b else f x j y b

def BranchRuns (c : Clock) (L : Nat) (v : Bool) (P : Listing) (k : Nat)
    (d : Clock) (F : RecoveryFn) :=
  (∀ x j y, choose L y = v → shrinkingTape (F x j y)) ∧
  ∀ x j y b, choose L y = v → j ≤ leading x → y.length ≤ packetClock.bound x.length →
    b.length ≤ c.bound x.length →
    Route P (sliced 0 x y b j (zeros (k+5))) (d.bound x.length)
      (trialReturn P (k+6) j x (F x j y b))

def dispatchBudget (L : Nat) (d e : Clock) :=
  (applyBudget (selectClock L) (clockBudget packetClock)).add
    (((fixed 1).add ((clockBudget d).add (clockBudget e))).add (fixed 1))

theorem dispatchRuns {c d e : Clock} {L k : Nat} {D V : Listing} {f g : RecoveryFn}
    (a : BranchRuns c L false D k d f) (b : BranchRuns c L true V k e g) :
    PacketRuns c (dispatch L D V) (k+2) (dispatchBudget L d e).clock (pickFn L f g) := by
  constructor
  · intro x j y u z h
    unfold pickFn at h
    cases t : choose L y with
    | false => rw [t] at h; exact a.left x j y t u z h
    | true => rw [t] at h; exact b.left x j y t u z h
  · intro x j y u l w m
    let H : Head := ⟨x,y,u,tally j⟩
    have p := (selectRun L H (zeros k)).grow (monotoneClock (selectClock L) w)
    have z : H.y = y := rfl
    rw [z] at p
    have t := (dispatchBudget L d e).covers x.length
    unfold pickFn
    cases v : choose L y with
    | false =>
      rw [v] at p
      have i := directRun D V H (zeros k) (k+6) j _ _ (a.right x j y u v l w m)
      have q := Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.le_add_right (d.bound x.length) (e.bound x.length)) 1) 1
      exact (follow p (i.weaken q)).weaken t
    | true =>
      rw [v] at p
      have i := votingRun D V H (zeros k) (k+6) j _ _ (b.right x j y u v l w m)
      have q := Nat.le_trans (Nat.add_le_add_left
        (Nat.le_add_left (e.bound x.length) (d.bound x.length)) 1) (Nat.le_succ _)
      exact (follow p (i.weaken q)).weaken t
#print axioms dispatchRuns
end SatReview.Gen.Hist.VM.Selector
