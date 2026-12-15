import DotNat
namespace SatReview.Gen.Hist
open Names
theorem sqPlus (a b : Nat) : square (a+b) = square a+square b + 2*(a*b) := by
  unfold square
  rw [Rank.addProduct,Nat.mul_add,Nat.mul_add b,Nat.add_comm (b*a),swapPair,
    Nat.mul_comm b a,twiceN]

theorem vecPlus (m : Nat) (f g : Nat → Nat) :
    normN m (fun j => f j + g j) = normN m f + normN m g + 2*dotN m f g := by
  unfold normN dotN
  rw [← scaleSum,← addSums,← addSums]
  exact sumCongr _ _ _ (fun i _ => sqPlus _ _)

theorem triangleNat {m k u v : Nat} {f g : Nat → Nat}
    (a : square k * normN m f ≤ square u)
    (b : square k * normN m g ≤ square v) :
    square k * normN m (fun i => f i + g i) ≤ square (u+v) := by
  have l : square k * dotN m f g ≤ u*v := by
    apply unSquare
    rw [sqScale,sqScale]
    have e := Nat.mul_le_mul_left (square (square k)) (cauchyNat m f g)
    have q : square (square k)*(normN m f*normN m g) =
        square k*normN m f*(square k*normN m g) := mulPair _ _ _ _
    rw [q] at e
    exact Nat.le_trans e (Nat.mul_le_mul a b)
  rw [vecPlus,Nat.mul_add,Nat.mul_add,rotateProduct _ 2,sqPlus]
  exact Nat.add_le_add (Nat.add_le_add a b) (Nat.mul_le_mul_left _ l)

theorem triangleSum (k m n : Nat) (F : Nat → Nat → Nat) (h : Nat → Nat)
    (p : ∀ j, j < n → square k * normN m (F j) ≤ square (h j)) :
    square k * normN m (fun i => sumFirst (fun j => F j i) n) ≤ square (sumFirst h n) := by
  induction n with
  | zero =>
    have q : normN m (fun _ => 0) = 0 := (addConst (square 0) m).trans (Nat.mul_zero m)
    have e : square k * normN m (fun _ => 0) ≤ square 0 := by
      rw [q,Nat.mul_zero]
      exact Nat.zero_le _
    exact e
  | succ n ih =>
    exact triangleNat (ih (fun j l => p j (Nat.lt_trans l (Nat.lt_succ_self _))))
      (p n (Nat.lt_succ_self _))

#print axioms sqPlus
#print axioms vecPlus
#print axioms triangleNat
#print axioms triangleSum
end SatReview.Gen.Hist
