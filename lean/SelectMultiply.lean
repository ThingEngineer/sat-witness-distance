import SelectRipple
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
-- Repeated addition with an arbitrary initial value. The live width
-- grows by at most one per repetition, independently of the integer value.
def times (a : Bits) : Nat → Bits → Bits
  | 0,b => b
  | n+1,b => times a n (added a b false)

theorem timesVal (a b : Bits) (n : Nat) :
    val (times a n b) = val a*n+val b := by
  induction n generalizing b with
  | zero => rw [Nat.mul_zero,Nat.zero_add]; rfl
  | succ n ih =>
    rw [times,ih,addedVal,Nat.mul_succ,Nat.add_assoc (val a*n)]
    rfl

theorem timesTidy {a b : Bits} (l : tidy a) (h : tidy b) (n : Nat) : tidy (times a n b) := by
  induction n generalizing b with
  | zero => exact h
  | succ _ ih => exact ih (cleanSum l h false)

theorem timesWidth {a b : Bits} {k : Nat} (l : a.length ≤ k) (h : b.length ≤ k) (n : Nat) :
    (times a n b).length ≤ k+n := by
  induction n generalizing b k with
  | zero => exact h
  | succ n ih =>
    have e := ih (Nat.le_trans l (Nat.le_succ _)) (sumSize l h false)
    rw [Nat.succ_add] at e
    exact e

def addAndSave := connect addCode (push 9 false)
def multiply := loopBlock 8 addAndSave
def work (h : Head) (a b : Bits) (n k : Nat) (r : Bank) :=
  regs h a b [] [] (tally n::tally k::r)

theorem saveStep (h : Head) (a b : Bits) (n k : Nat) (r : Bank) (u : Nat)
    (l : a.length ≤ u) (t : b.length ≤ u) :
    Runs addAndSave (work h a b n k r) (addTime u+1)
      (work h a (added a b false) n (k+1) r) :=
  (adderRun h a b (tally n::tally k::r) u l t).thenRun
    (pushRun [h.x,h.y,h.tape,h.level,a,added a b false,[],[],tally n] (tally k) r false)

theorem multiplyRun (h : Head) (a b : Bits) (n k : Nat) (r : Bank) (u z : Nat)
    (l : a.length ≤ z) (t : b.length ≤ z) (bound : z+n ≤ u) :
    Runs multiply (work h a b n k r) (loopCost (addTime u+1) n)
      (work h a (times a n b) 0 (n+k) r) := by
  induction n generalizing k z b with
  | zero =>
    rw [Nat.zero_add k]
    exact loopZero addAndSave [h.x,h.y,h.tape,h.level,a,b,[],[]] (tally k::r)
  | succ n ih =>
    have g := Nat.le_trans (Nat.le_add_right _ _) bound
    have e := saveStep h a b n k r u (Nat.le_trans l g) (Nat.le_trans t g)
    have p : z+1+n ≤ u := by rw [Nat.succ_add]; exact bound
    have i := ih (added a b false) (k+1) (z+1) (Nat.le_trans l (Nat.le_succ _)) (sumSize l t false) p
    rw [loopTick,Nat.succ_add n k]
    exact loopNext [h.x,h.y,h.tape,h.level,a,b,[],[]] (tally n) (tally k::r)
      e ⟨_,_,_,_,_,_,_,_,rfl⟩ i
#print axioms timesVal
#print axioms timesTidy
#print axioms timesWidth
#print axioms saveStep
#print axioms multiplyRun
end SatReview.Gen.Hist.VM.Selector
