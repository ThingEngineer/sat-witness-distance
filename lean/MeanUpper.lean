import MeanLower
namespace SatReview.Gen.Hist
open Names
theorem twiceN (a : Nat) : 2*a = a+a := by rw [Nat.succ_mul 1,Nat.one_mul]

theorem sqPair (a b : Nat) : square (a+b) ≤ 2*(square a + square b) := by
  have e : square (a+b) = square a + square b + linear a b := by
    unfold square linear
    rw [Rank.addProduct,Nat.mul_add,Nat.mul_add b,Nat.add_comm (b*a),swapPair]
  rw [e,twiceN]
  exact Nat.add_le_add_left (young a b) _

theorem sqFour (a b c d : Nat) : square ((a+b)+(c+d)) ≤
    4*((square a + square b) + (square c + square d)) := by
  have u := Nat.le_trans (sqPair (a+b) (c+d))
    (Nat.mul_le_mul_left 2 (Nat.add_le_add (sqPair a b) (sqPair c d)))
  rw [← Nat.mul_add,← Rank.reassoc] at u
  exact u

def energy (K : Nat) (f : Nat → Nat) (t : Nat) := square (amplitude K f t)

theorem pointUpper (K : Nat) (f : Nat → Nat) (b : Box) :
    square (mixed f b) ≤ diag (energy K f) b + off (energy K f) b := by
  have e : 2*mixed f b ≤ diag (amplitude K f) b + off (amplitude K f) b := by
    unfold mixed diag off amplitude
    rw [← deltaScale,Nat.mul_add,Nat.mul_add]
    exact Nat.le_trans (deltaTriangle _ _ (K+K))
      (Nat.add_le_add (deltaAdd _ _ _ _) (deltaAdd _ _ _ _))
  have u := Nat.le_trans (squareLe e) (sqFour _ _ _ _)
  rw [sqScale] at u
  exact Nat.le_of_mul_le_mul_left u (by decide)

theorem meanUpper {P : Nat} {bs : Nat → Box} (h : Balanced P P bs)
    (K : Nat) (f : Nat → Nat) :
    sqTotal f bs (P*P) ≤ P*(4*sumFirst (energy K f) P) := by
  have e := h.right (energy K f)
  rw [fourMul] at e
  rw [← e]
  exact firstMono _ _ _ (fun i _ => pointUpper K f (bs i))

#print axioms twiceN
#print axioms sqPair
#print axioms sqFour
#print axioms pointUpper
#print axioms meanUpper
end SatReview.Gen.Hist
