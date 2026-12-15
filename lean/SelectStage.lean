import SelectReuse
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
def loadBits (i : Nat) : Bits → Listing
  | [] => []
  | x::xs => connect (loadBits i xs) (push i x)

theorem loadRun (p r : Bank) (a : Bits) :
    Runs (loadBits p.length a) (p++([]::r)) a.length (p++(a::r)) := by
  induction a with
  | nil => exact Route.stay _
  | cons x a ih => exact ih.thenRun (pushRun p a r x)

def stage (seed : Bits) := connect (loadBits 5 seed) (connect multiply reuse)
def stageTime (u : Nat) := u+(loopCost (addTime u+1) u+reuseTime u)

theorem stageRun (h : Head) (r : Bank) (n k u : Nat) (a b : Bits)
    (l : a.length ≤ k) (e : b.length ≤ k) (z : k+n ≤ u) :
    Runs (stage b) (work h a [] n 0 r) (stageTime u) (work h (times a n b) [] n 0 r) := by
  have t := Nat.le_trans (Nat.le_add_right _ _) z
  have v := Nat.le_trans (Nat.le_add_left _ _) z
  have i := (loadRun [h.x,h.y,h.tape,h.level,a] ([]::[]::tally n::[]::r) b).grow (Nat.le_trans e t)
  have g := (multiplyRun h a b n 0 r u k l e z).grow
    (Nat.succ_le_succ (Nat.mul_le_mul_left _ v))
  have f := reuseRun h a (times a n b) r n u (Nat.le_trans l t) (Nat.le_trans (timesWidth l e n) z) v
  exact i.thenRun (g.thenRun f)

def stages : Nat → Listing
  | 0 => []
  | j+1 => connect (stages j) (stage [])

def raised (n : Nat) (a : Bits) : Nat → Bits
  | 0 => a
  | j+1 => times (raised n a j) n []

theorem raisedVal (n : Nat) (a : Bits) (j : Nat) :
    val (raised n a j) = val a*n^j := by
  induction j with
  | zero => rw [Nat.pow_zero,Nat.mul_one]; rfl
  | succ j ih => rw [raised,timesVal,ih,Nat.pow_succ,Rank.reassoc]; rfl

theorem raisedClean (n : Nat) {a : Bits} (l : tidy a) (j : Nat) : tidy (raised n a j) := by
  induction j with
  | zero => exact l
  | succ j ih => exact timesTidy ih (show tidy [] from True.intro) n

theorem raisedSize {n k : Nat} {a : Bits} (l : a.length ≤ k) (j : Nat) :
    (raised n a j).length ≤ k + n*j := by
  induction j with
  | zero => exact l
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact timesWidth ih (show ([] : Bits).length ≤ _ from Nat.zero_le _) n

theorem stagesRun (h : Head) (r : Bank) (n k u : Nat) (a : Bits) (j : Nat)
    (l : a.length ≤ k) (z : k+n*j ≤ u) :
    Runs (stages j) (work h a [] n 0 r) (stageTime u*j) (work h (raised n a j) [] n 0 r) := by
  induction j with
  | zero => exact Route.stay _
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc] at z
    rw [Nat.mul_succ]
    exact (ih (Nat.le_trans (Nat.le_add_right _ _) z)).thenRun
      (stageRun h r n _ u _ [] (raisedSize l j) (Nat.zero_le _) z)
#print axioms loadRun
#print axioms stageRun
#print axioms raisedVal
#print axioms raisedClean
#print axioms raisedSize
#print axioms stagesRun
end SatReview.Gen.Hist.VM.Selector
