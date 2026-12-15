import TrialContract
namespace SatReview.Gen.Hist.VM
open Names
variable {P T : Listing} {p ok k : Nat} {c d : Clock} {F : TrialFn}

theorem loopRun (l : LoopAt P T p ok) (a : TrialRuns c T k d F)
    (x b : Bits) (j : Nat) (h : j ≤ leading x+1) (e : b.length ≤ c.bound x.length) :
    Route P (roundState p x b j ([]::zeros k)) ((1+d.bound x.length+1)*j+1)
      (resultState (p+1+T.length+2) ok k x (sweep F x j b)) := by
  induction j generalizing b with
  | zero => exact pull3 l.test x [] b [] ([]::zeros k)
  | succ j ih =>
    have r := pull3 l.test x [] b (tally (j+1)) ([]::zeros k)
    have u := shiftRoute l.body (a.right x j b (Nat.le_of_succ_le_succ h) e)
    rw [Nat.mul_succ,Nat.add_comm ((1+d.bound x.length+1)*j),Nat.add_assoc,sweep]
    cases m : F x j b with
    | miss z =>
      rw [m] at u
      have v := ((r.join u).join (take1 l.back x [] (z::tally j::[]::zeros k)))
      exact v.join (ih z (Nat.le_of_succ_le h) (Nat.le_trans (a.left x j b z m) e))
    | hit w =>
      rw [m] at u
      have v := (r.join u).join (take2 l.done w x [] ([]::[]::zeros k))
      exact v.weaken (Nat.le_add_right _ _)

theorem shrinkSweep (a : TrialRuns c T k d F) (x : Bits) (j : Nat) :
    shrinkingTape (sweep F x j) := by
  induction j with
  | zero =>
    intro b z h
    cases h
    exact Nat.le_refl _
  | succ j ih =>
    intro b z h
    rw [sweep] at h
    cases e : F x j b with
    | hit w => rw [e] at h; cases h
    | miss r =>
      rw [e] at h
      exact Nat.le_trans (ih r z h) (a.left x j b r e)
#print axioms loopRun
#print axioms shrinkSweep
end SatReview.Gen.Hist.VM
