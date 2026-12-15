import VotingSize
namespace SatReview.Gen.Hist.Walsh
open Names
def sourceCap (q : Chance) (n c : Nat) :=
  sizeCap q n c (dimension n c) (sideLength q)

theorem coinBound (q : Chance) (m : Program) (n : Nat) (g : CNF n) :
    PolyAt (sourceCap q n g.length) (stageFactor q m) (1 + stagePower m) (uniformCoins q m n g) := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    unfold uniformCoins
    dsimp only
    unfold recoveryCoins
    cases Nat.lt_or_ge (n+1) (addressBits (dimension (n+1) g.length) (sideLength q)) with
    | inl h => rw [if_neg (Nat.not_le_of_gt h)]; exact Nat.zero_le _
    | inr h =>
      rw [if_pos h]
      exact liftBoundAt (totalCoins q m _) (sizeBound q g _ _)

-- This is the actual rank limit passed to the final scan in each branch.
def scanLimit (q : Chance) (m : Program) {e : Nat} (g : CNF (e+1)) (b : Bits) :=
  let d := dimension (e+1) g.length
  let L := sideLength q
  if addressBits d L ≤ e+1 then
    let base := instanceFor g d L
    (lastVote q (stageAllowance q m (votingScale q base)) m base b).snd
  else 2^(e+1)

theorem scanBound {q : Chance} {m : Program}
    {e : Nat} {g : CNF (e+1)} (wf : Width g) {b : Bits}
    (hb : b.length = uniformCoins q m (e+1) g) :
    let P := periodCap (dimension (e+1) g.length) (sideLength q)
    scanLimit q m g b < P+P := by
  let d := dimension (e+1) g.length
  let L := sideLength q
  let base := instanceFor g d L
  let P := periodCap d L
  have p : 2^base.r ≤ P := by rw [packedBits]; exact periodBound d L
  unfold scanLimit
  dsimp only
  cases Nat.lt_or_ge (e+1) (addressBits d L) with
  | inl h =>
    rw [if_neg (Nat.not_le_of_gt h)]
    have a := directBound (Nat.not_le_of_gt h)
    exact Nat.lt_of_lt_of_le a.left (Nat.le_trans (periodBound d L) (Nat.le_add_right _ _))
  | inr h =>
    rw [if_pos h]
    have len : b.length = recoveryCoins q m g d L := hb
    rw [recoveryCoins,if_pos h] at len
    have z := explicitMoments d
    have t : packedLength (explicitAxis d) (explicitAxis d) (square L) ≤ e+1 := by
      rw [packedLength,z.right.left]
      exact h
    have r := automaticError (g:=g) (q:=q) h
    have a := generatedSchedule z.left z.left (sidePositive q) (Nat.le_refl _) t
      z.right.right.right.right (explicitRoom (dimensionPositive _ _) r)
    have f := allAllowances (fitsScale q base) m (packedMass a)
    have s := votingStops a.packing.layout (packedLegal wf t) rfl f b len
    exact Nat.lt_of_lt_of_le s.left (Nat.add_le_add p p)

theorem scanUsed (q : Chance) (m : Program) {e : Nat} (g : CNF (e+1)) (b : Bits) :
    ∃ last : Input, last.limit = scanLimit q m g b ∧
      uniformWitness q m (e+1) g b = extract last g := by
  let d := dimension (e+1) g.length
  let L := sideLength q
  let base := instanceFor g d L
  have u : uniformWitness q m (e+1) g b = recover q m g d L b := rfl
  rw [u]
  unfold scanLimit recover
  dsimp only
  cases Nat.lt_or_ge (e+1) (addressBits d L) with
  | inl h =>
    rw [if_neg (Nat.not_le_of_gt h),if_neg (Nat.not_le_of_gt h)]
    exact ⟨input g 0 (2^(e+1)) [] [],rfl,rfl⟩
  | inr h =>
    rw [if_pos h,if_pos h]
    exact ⟨atStage base (lastVote q (stageAllowance q m (votingScale q base)) m base b),rfl,rfl⟩
#print axioms coinBound
#print axioms scanBound
#print axioms scanUsed
end SatReview.Gen.Hist.Walsh
