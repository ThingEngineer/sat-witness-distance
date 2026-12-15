import WitnessSplit
namespace SatReview.Gen.Hist.VM
open Names
theorem pairSize (x w : Bits) :
    x.length ≤ (paired x w).length ∧ w.length ≤ (paired x w).length := by
  rw [paired,unarySize,lenCat]
  exact ⟨Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _),
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)⟩

theorem linearStep {a n : Nat} (k : Nat) (h : a ≤ n) : k*a+1 ≤ (k+1)*(n+1) := by
  rw [Nat.succ_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_trans h (Nat.le_succ _))) (Nat.zero_lt_succ _)

theorem unpackBound {a n : Nat} (h : a ≤ n) : unpackCost a ≤ 10*(n+1) := by
  have l := Nat.add_le_add (Nat.add_le_add (linearStep 2 h) (linearStep 3 h)) (linearStep 2 h)
  rw [← Rank.addProduct,← Rank.addProduct] at l
  exact l

def verifierClock : Clock := ⟨14,1⟩

theorem checkerBound (x w : Bits) :
    unpackCost x.length+(2*w.length+1+1) ≤ verifierClock.bound (paired x w).length := by
  have e := pairSize x w
  have l := Nat.add_le_add (unpackBound e.left)
    (Nat.add_le_add (linearStep 2 e.right) (linearStep 0 e.right))
  rw [Nat.zero_mul,← Rank.addProduct,← Rank.addProduct] at l
  unfold Clock.bound verifierClock
  dsimp only
  rw [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  exact l

def verifier (ops : Code) := machine (checker ops) 2 verifierClock

theorem deterministicRun {P : Listing} {k n : Nat} {x : Bits} {v : Bool} (b : Clock)
    (l : n ≤ b.bound x.length) (a : Solves P (initial k x) n 0 (fun _ => v)) (r : Bits) :
    (run (machine P k b) x r).fst = v := by
  cases (machineLaw b (a.weaken l)).image _ (Nat.le_refl _) r with
  | intro _ h => exact h.right

theorem verifierEq (ops : Code) (x w r : Bits) :
    (run (verifier ops) (paired x w) r).fst = (execute ops w.length ⟨0,x,[]⟩ w).fst :=
  deterministicRun verifierClock (checkerBound x w) (checkedRun ops x w) r
#print axioms pairSize
#print axioms linearStep
#print axioms unpackBound
#print axioms checkerBound
#print axioms deterministicRun
#print axioms verifierEq
end SatReview.Gen.Hist.VM
