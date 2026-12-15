import MissCleanup
namespace SatReview.Gen.Hist.VM
open Names
open Iso Iso.Budget
def clearTime (n t : Nat) := t+1+(2*n+1)+(2*n+1)

theorem cleanupRun (x b : Bits) (k : Nat) :
    Route cleanup (resting 0 k x b) (clearTime x.length b.length) (ready 18 k x []) := by
  let r := []::[]::zeros k
  have z := returnOriginal (rev x []) [] r
  rw [revLen,List.length_nil,Nat.add_zero,undo] at z
  exact ((clearTape x b r).join (sendOriginal x [] r)).join z

def worker (T : Listing) :=
  let p := sweepSize T*16
  retries T (p+18) 16 0 ++ cleanup.map (relocate p)

theorem workerExit (T : Listing) : (worker T).length+11 = sweepSize T*16+18 := by
  unfold worker
  dsimp only
  rw [lenCat,retrySize,mapLen]
  rfl

def workTime (c d : Clock) (n : Nat) := sweepTime d n*16+clearTime n (c.bound n)

def workBudget (c d : Clock) : Budget (workTime c d) :=
  let s := Budget.size
  let sw := ((fixed 5).mul s).add (fixed 4)
  let one := ((fixed 1).add (clockBudget d)).add (fixed 1)
  let round := sw.add ((one.mul (s.add (fixed 1))).add (fixed 1))
  let side := ((fixed 2).mul s).add (fixed 1)
  (round.mul (fixed 16)).add ((((clockBudget c).add (fixed 1)).add side).add side)

theorem workerRuns {T : Listing} {k : Nat} {c d : Clock} {F : TrialFn}
    (a : TrialRuns c T k d F) :
    Produces c (worker T) k (workBudget c d).clock (proposed F) := by
  intro x b e
  refine ⟨zeros k,?_⟩
  apply Route.weaken _ ((workBudget c d).covers _)
  have l := placed (worker T)
  unfold worker at l
  dsimp only at l
  have h := placedParts l
  have r := h.right
  rw [retrySize,Nat.zero_add] at r
  have u := retryRun a x 16 0 h.left b (Nat.le_of_eq e)
  rw [Nat.zero_add] at u
  unfold proposalEnd proposed
  rw [workerExit]
  cases m : many F x b with
  | hit w =>
    unfold many at m
    rw [m] at u
    exact u.weaken (Nat.le_add_right _ _)
  | miss z =>
    unfold many at m
    rw [m] at u
    have t := shiftRoute (p:=sweepSize T*16) r (cleanupRun x z k)
    have j := Nat.le_trans (shrinkMany a x 16 b z m) (Nat.le_of_eq e)
    exact u.join (t.weaken (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.succ_le_succ j) _) _))
#print axioms cleanupRun
#print axioms workerExit
#print axioms workerRuns
end SatReview.Gen.Hist.VM
