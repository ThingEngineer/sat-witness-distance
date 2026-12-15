import SignCounts
namespace SatReview.Gen.Hist
open Names
theorem deltaSplit (x y : Nat) : x+delta x y = y ∨ y+delta x y = x := by
  cases Nat.lt_or_ge x y with
  | inl l =>
    have e := widthSplit (Nat.le_of_lt l)
    rw [(gapEq e).left]
    exact Or.inl e
  | inr g =>
    have e := widthSplit g
    rw [(gapEq e).right]
    exact Or.inr e

theorem deltaBounds (x y : Nat) : x ≤ y+delta x y ∧ y ≤ x+delta x y := by
  cases deltaSplit x y with
  | inl e => exact ⟨Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e))
      (Nat.le_add_right _ _),Nat.le_of_eq e.symm⟩
  | inr e => exact ⟨Nat.le_of_eq e.symm,Nat.le_trans
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e)) (Nat.le_add_right _ _)⟩

theorem deltaScale (m x y : Nat) : delta (m*x) (m*y) = m*delta x y := by
  cases deltaSplit x y with
  | inl e =>
    have h := congrArg (fun n => m*n) e
    dsimp only at h
    rw [Nat.mul_add] at h
    exact (gapEq h).left
  | inr e =>
    have h := congrArg (fun n => m*n) e
    dsimp only at h
    rw [Nat.mul_add] at h
    exact (gapEq h).right

theorem deltaShift (x y m : Nat) : delta (x+m) (y+m) = delta x y := by
  cases deltaSplit x y with
  | inl e => exact (gapEq (t:=delta x y) (by rw [Nat.add_right_comm,e] : x+m+delta x y = y+m)).left
  | inr e => exact (gapEq (t:=delta x y) (by rw [Nat.add_right_comm,e] : y+m+delta x y = x+m)).right

theorem deltaTriangle (x y z : Nat) : delta x y ≤ delta x z + delta y z := by
  apply underDelta
  · have h := Nat.le_trans (deltaBounds x z).left
      (Nat.add_le_add_right (deltaBounds y z).right _)
    rw [Nat.add_assoc,Nat.add_comm (delta y z)] at h
    exact h
  · have h := Nat.le_trans (deltaBounds y z).left
      (Nat.add_le_add_right (deltaBounds x z).right _)
    rw [Nat.add_assoc] at h
    exact h

theorem deltaAdd (a b c d : Nat) : delta (a+c) (b+d) ≤ delta a b + delta c d := by
  apply underDelta
  · have h := Nat.add_le_add (deltaBounds a b).left (deltaBounds c d).left
    rw [swapPair] at h
    exact h
  · have h := Nat.add_le_add (deltaBounds a b).right (deltaBounds c d).right
    rw [swapPair] at h
    exact h

theorem deltaSum (a b : Nat → Nat) (n : Nat) :
    delta (sumFirst a n) (sumFirst b n) ≤ sumFirst (fun i => delta (a i) (b i)) n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [sumFirst,sumFirst,sumFirst]
    exact Nat.le_trans (deltaAdd _ _ _ _) (Nat.add_le_add_right ih _)

#print axioms deltaSplit
#print axioms deltaBounds
#print axioms deltaScale
#print axioms deltaShift
#print axioms deltaTriangle
#print axioms deltaAdd
#print axioms deltaSum
end SatReview.Gen.Hist
