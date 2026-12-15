import RawMoments
namespace SatReview.Gen.Hist
open Names
theorem powerSum (d i j : Nat) : d^(i+j) = d^i*d^j := by
  induction j with
  | zero => exact (Nat.mul_one _).symm
  | succ j ih => rw [Nat.add_succ,Nat.pow_succ,ih,Nat.pow_succ d j,Rank.reassoc]

theorem powerSq (d i : Nat) : square (d^i) = d^(i+i) := (powerSum d i i).symm
theorem scaleFits (D : Nat) (large : 512 ≤ D^2) :
    let x := 2*(D^2)
    8*(square x*square (2*x)) ≤ D^10 := by
  dsimp only
  have e : square (2*D^2) = 4*D^4 := by rw [sqScale,powerSq]; rfl
  have t : square (2*(2*D^2)) = 16*D^4 := by
    rw [sqScale,e,← Rank.reassoc]; rfl
  rw [t,e,mulPair,← Rank.reassoc,← powerSum]
  exact Nat.le_trans (Nat.mul_le_mul_right (D^8) large) (Nat.le_of_eq (powerSum D 2 8).symm)

theorem squareLe {x y : Nat} (h : x ≤ y) : square x ≤ square y := Nat.mul_le_mul h h
theorem unSquare {x y : Nat} (h : square x ≤ square y) : x ≤ y := by
  cases Nat.lt_or_ge y x with
  | inr ge => exact ge
  | inl lt =>
    have l := Nat.mul_lt_mul_of_pos_left lt (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)
    exact False.elim (Nat.not_le_of_gt l (Nat.le_trans h (Nat.mul_le_mul_right y (Nat.le_of_lt lt))))

theorem excess {n x d W S g : Nat} (np : 0 < n) (xp : 0 < x) (dp : 0 < d)
    (w : square d ≤ W) (threshold : 2*(x*four g) ≤ d)
    (first : square n*W ≤ square (x*S)) :
    ∃ Y, 0 < Y ∧ S = n*four g + Y ∧ square n*W ≤ square (2*x)*square Y := by
  have u := Nat.le_trans (Nat.mul_le_mul_left (square n) w) first
  rw [← sqScale] at u
  have l := unSquare u
  have bound := Nat.le_trans (Nat.mul_le_mul_left n threshold) l
  rw [rotateProduct 2 x,rotateProduct n x,rotateProduct n 2] at bound
  have b := Nat.le_of_mul_le_mul_left bound xp
  rw [Nat.succ_mul 1,Nat.one_mul] at b
  cases Nat.le.dest (Nat.le_trans (Nat.le_add_right _ _) b) with
  | intro Y eq =>
    rw [← eq] at b
    have v := Nat.add_le_add_right (plusCancel b) Y
    rw [eq] at v
    have yz : 0 < Y := by
      cases Y with
      | zero =>
        have bad := Nat.le_trans (Nat.le_trans l (Nat.mul_le_mul_left x v)) (Nat.le_of_eq (Nat.mul_zero x))
        exact False.elim (Nat.not_le_of_gt (Nat.mul_pos np dp) bad)
      | succ => exact Nat.zero_lt_succ _
    refine ⟨Y,yz,eq.symm,?_⟩
    rw [← sqScale,Rank.reassoc,rotateProduct 2 x,Nat.succ_mul 1,Nat.one_mul]
    exact Nat.le_trans first (squareLe (Nat.mul_le_mul_left x v))

#print axioms powerSum
#print axioms powerSq
#print axioms scaleFits
#print axioms squareLe
#print axioms unSquare
#print axioms excess
end SatReview.Gen.Hist
