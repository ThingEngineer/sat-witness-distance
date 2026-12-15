import MomentExample
namespace SatReview.Gen.Hist
open Names
-- Clear the denominators of the mean and mean square without square roots.
def absTotal (f : Nat → Nat) (bs : Nat → Box) (n : Nat) :=
  sumFirst (fun i => mixed f (bs i)) n
def sqTotal (f : Nat → Nat) (bs : Nat → Box) (n : Nat) :=
  sumFirst (fun i => square (mixed f (bs i))) n

theorem mulPair (x y z w : Nat) : (x*y)*(z*w) = (x*z)*(y*w) := by
  rw [Rank.reassoc,rotateProduct y,← Rank.reassoc x z]

theorem linearTotal (A C : Nat) (f : Nat → Nat) (bs : Nat → Box) (n : Nat) :
    firstTotal A C f bs n = linear C (A*absTotal f bs n) := by
  have same (x : Nat) : linear C (A*x) = (C*A+C*A)*x := by
    unfold linear
    rw [Rank.addProduct,Rank.reassoc C A x,Nat.mul_comm (A*x)]
  rw [same]
  exact (sumCongr _ (fun i => (C*A+C*A)*mixed f (bs i)) n
    (fun _ _ => same _)).trans (scaleSum _ _ _)

theorem sqScale (u v : Nat) : square (u*v) = square u*square v := mulPair u v u v
theorem scaledSquare (A : Nat) (f : Nat → Nat) (bs : Nat → Box) (n : Nat) :
    secondTotal A f bs n = square A*sqTotal f bs n :=
  (sumCongr _ (fun i => square A*square (mixed f (bs i))) n
    (fun _ _ => sqScale _ _)).trans (scaleSum _ _ _)

theorem crossRaw (n Y Q : Nat) :
    (n*Q)*((n*Y)*Y) = n*(n*(square Y*Q)) := by
  rw [Rank.reassoc n Y,Rank.reassoc,rotateProduct Q,Nat.mul_comm Q]
  rfl

theorem rawCertificate {n Y Q g : Nat} {f : Nat → Nat} {bs : Nat → Box}
    (N : Nat) (p : 0 < n) (u : 0 < Y) (v : 0 < Q)
    (h : absTotal f bs n = n*four g + Y) (q : sqTotal f bs n ≤ Q) :
    Moments N g (n*Y) (n*Q) (n*(square Y*Q)) f bs n := by
  refine ⟨Nat.mul_pos p (Nat.mul_pos (Nat.mul_pos u u) v),?_,?_⟩
  · rw [linearTotal,h,Nat.mul_add,rotateProduct (n*Y) n]
    unfold linear
    rw [Nat.mul_add (n*Q),Rank.addProduct,rotateProduct (n*Q) n,
      Rank.reassoc n ((n*Y)*four g),Nat.mul_comm ((n*Y)*Y),crossRaw,
      swapPair,Nat.mul_add]
    exact Nat.le_refl _
  · rw [scaledSquare]
    apply Nat.le_trans (Nat.mul_le_mul_left _ q)
    rw [sqScale,Rank.reassoc,← Rank.reassoc n n]
    exact Nat.le_refl _

theorem rawSize {n Y Q B : Nat} (h : 8*(n*Q) ≤ B*square Y) :
    8*square (n*Q) ≤ B*(n*(square Y*Q)) := by
  have a := Nat.mul_le_mul_right (n*Q) h
  rw [Rank.reassoc 8,Rank.reassoc B,rotateProduct (square Y) n] at a
  exact a

#print axioms mulPair
#print axioms linearTotal
#print axioms sqScale
#print axioms scaledSquare
#print axioms crossRaw
#print axioms rawCertificate
#print axioms rawSize
end SatReview.Gen.Hist
