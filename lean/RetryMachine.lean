import SweepMachine
namespace SatReview.Gen.Hist.VM
open Names
theorem retrySize (T : Listing) (ok n p : Nat) : (retries T ok n p).length = sweepSize T*n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [retries,lenCat,roundSize,ih,Nat.mul_succ,Nat.add_comm (sweepSize T*n)]

theorem retryRun {P T : Listing} {ok k : Nat} {c d : Clock} {F : TrialFn}
    (a : TrialRuns c T k d F) (x : Bits) (n p : Nat) (l : Placed P p (retries T ok n p))
    (b : Bits) (e : b.length ≤ c.bound x.length) :
    Route P (resting p k x b) (sweepTime d x.length*n)
      (resultState (p+sweepSize T*n) ok k x (iterations (oneSweep F x) n b)) := by
  induction n generalizing p b with
  | zero => exact Route.stay _
  | succ n ih =>
    rw [retries] at l
    have h := placedParts l
    have j := h.right
    rw [roundSize] at j
    have u := sweepRun h.left a x b e
    rw [iterations,Nat.mul_succ,Nat.mul_succ,Nat.add_comm (sweepTime d x.length*n),
      Nat.add_comm (sweepSize T*n),← Nat.add_assoc p]
    cases m : oneSweep F x b with
    | hit w =>
      rw [m] at u
      exact u.weaken (Nat.le_add_right _ _)
    | miss z =>
      rw [m] at u
      exact u.join (ih _ j z (Nat.le_trans (shrinkSweep a x (leading x+1) b z m) e))

theorem shrinkMany {T : Listing} {k : Nat} {c d : Clock} {F : TrialFn}
    (a : TrialRuns c T k d F) (x : Bits) (n : Nat) : shrinkingTape (iterations (oneSweep F x) n) := by
  induction n with
  | zero =>
    intro b z h
    cases h
    exact Nat.le_refl _
  | succ n ih =>
    intro b z h
    rw [iterations] at h
    cases e : oneSweep F x b with
    | hit w => rw [e] at h; cases h
    | miss r =>
      rw [e] at h
      exact Nat.le_trans (ih r z h) (shrinkSweep a x (leading x+1) b r e)
#print axioms retrySize
#print axioms retryRun
#print axioms shrinkMany
end SatReview.Gen.Hist.VM
