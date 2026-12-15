import ActualCenter
namespace SatReview.Gen.Hist
open Names
structure SignEstimates (D W K P : Nat) (f : Nat → Nat) : Prop where
  first : square P * W ≤ square (D^2 * sumFirst (amplitude K f) P)
  second : sumFirst (energy K f) P ≤ square (D^2)*(P*W)

variable {D W K P n : Nat} {f : Nat → Nat}

theorem transferMean (pos : 0 < P) (h : Centered K P n f)
    (s : SignEstimates D W K P f) :
    square (P*P)*W ≤ square ((2*D^2)*absTotal f (rectangle P n) (P*P)) := by
  have l := Nat.mul_le_mul_left (square P) s.first
  rw [← Rank.reassoc,← sqScale,← sqScale,rotateProduct P] at l
  have t := Nat.mul_le_mul_left (D^2) (meanLower pos h)
  rw [rotateProduct _ 2,← Rank.reassoc 2] at t
  exact Nat.le_trans l (squareLe t)

theorem transferEnergy (h : Balanced P P (rectangle P n)) (s : SignEstimates D W K P f) :
    sqTotal f (rectangle P n) (P*P) ≤ square (2*D^2)*((P*P)*W) := by
  have l := Nat.le_trans (meanUpper h K f)
    (Nat.mul_le_mul_left P (Nat.mul_le_mul_left 4 s.second))
  rw [rotateProduct P 4,rotateProduct P (square (D^2)),← Rank.reassoc P P,
      ← Rank.reassoc 4] at l
  rw [sqScale]
  exact l

theorem transferBounds {g d : Nat} {a : Nat → Nat}
    (h : Balanced P P (rectangle P n)) (c : Centered K P n f)
    (s : SignEstimates D W K P f)
    (eq : ∀ j, mixed a (rectangle P n j) = mixed f (rectangle P n j))
    (big : 512 ≤ D^2) (pos : 0 < d) (size : square d ≤ W)
    (slack : 2*((2*D^2)*four g) ≤ d) :
    PaperBounds D d W g a (rectangle P n) (P*P) := by
  refine ⟨big,pos,size,slack,?_,?_⟩
  · have e : absTotal a (rectangle P n) (P*P) = absTotal f (rectangle P n) (P*P) :=
      sumCongr _ _ _ (fun j _ => eq j)
    rw [e]
    exact transferMean h.left c s
  · have e : sqTotal a (rectangle P n) (P*P) = sqTotal f (rectangle P n) (P*P) :=
      sumCongr _ _ _ (fun j _ => congrArg square (eq j))
    rw [e]
    exact transferEnergy h s

#print axioms transferMean
#print axioms transferEnergy
#print axioms transferBounds
end SatReview.Gen.Hist
