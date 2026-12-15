import LevelLoop
namespace SatReview.Gen.Hist.VM
open Names
def sweepSize (T : Listing) := 7+1+T.length+2
def sweepCode (T : Listing) (p ok : Nat) :=
  roundHeader.map (relocate p) ++ loopCode T (p+7) ok

def sweepTime (d : Clock) (n : Nat) := 5*n+4+((1+d.bound n+1)*(n+1)+1)

theorem roundSize (T : Listing) (p ok : Nat) : (sweepCode T p ok).length = sweepSize T := by
  rw [sweepCode,lenCat,mapLen,loopSize,sweepSize,Nat.add_comm roundHeader.length, Nat.add_comm (7+1)]
  rfl

theorem sweepRun {P T : Listing} {p ok k : Nat} {c d : Clock} {F : TrialFn}
    (l : Placed P p (sweepCode T p ok)) (a : TrialRuns c T k d F) (x b : Bits)
    (e : b.length ≤ c.bound x.length) :
    Route P (resting p k x b) (sweepTime d x.length)
      (resultState (p+sweepSize T) ok k x (oneSweep F x b)) := by
  unfold sweepCode at l
  have h := placedParts l
  have z := h.right
  rw [mapLen] at z
  have r := shiftRoute (p:=p) h.left (roundWalk x b 0 0 ([]::zeros k))
  have u := loopRun (p:=p+7) (loopAt z) a x b (leading x+1) (Nat.le_refl _) e
  have y := r.join u
  have m : p+7+1+T.length+2 = p+sweepSize T := by
    rw [sweepSize,← Nat.add_assoc p,← Nat.add_assoc p,← Nat.add_assoc p]
  rw [m] at y
  have f := leadingLe x
  exact y.weaken (Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left 5 f) 4)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ f)) 1))

def retries (T : Listing) (ok : Nat) : Nat → Nat → Listing
  | 0,_ => []
  | n+1,p => sweepCode T p ok ++ retries T ok n (p+sweepSize T)
#print axioms roundSize
#print axioms sweepRun
end SatReview.Gen.Hist.VM
