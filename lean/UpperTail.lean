import LowerTail
namespace SatReview.Gen.Hist
open Names
def tooLarge (w : Coeff) (d n : Nat) (u : Draw) :=
  if sumEnergy w d n u ≤ 16*(n*coeffSize d w) then 0 else 1

theorem powerMark (n s x : Nat) :
    ((16*x)^n + 1)*(if s ≤ 16*x then 0 else 1) ≤ 2*s^n := by
  cases Nat.lt_or_ge (16*x) s with
  | inr g => rw [if_pos g,Nat.mul_zero]; exact Nat.zero_le _
  | inl l =>
    rw [if_neg (Nat.not_le_of_gt l),Nat.mul_one,twiceN]
    exact Nat.add_le_add (Nat.pow_le_pow_of_le_left (Nat.le_of_lt l) _)
      (powerPositive (Nat.lt_of_le_of_lt (Nat.zero_le _) l) _)

theorem highFactor {k : Nat} (p : 0 < k) (x : Nat) :
    2^k*(2*(5*x)^(64*k)) ≤ (16*x)^(64*k) := by
  have e : 2^k*2 ≤ 2^(64*k) := by
    have a : k+1 ≤ 64*k := by
      have l := Nat.add_le_add_left p k
      rw [← twiceN] at l
      exact Nat.le_trans l (Nat.mul_le_mul_right k (by decide))
    rw [← Nat.pow_succ]
    exact Nat.pow_le_pow_of_le_right (by decide) a
  rw [← Rank.reassoc]
  have g := Nat.mul_le_mul_right ((5*x)^(64*k)) e
  rw [← powerTimes,← Rank.reassoc] at g
  exact Nat.le_trans g (Nat.pow_le_pow_of_le_left (Nat.mul_le_mul_right _ (by decide)) _)

theorem upperTail {w : Coeff} {d K k : Nat} (h : direction d K w) (p : 0 < k) :
    let n := 64*k
    2^k*(matrixSpace d n).total (tooLarge w d n) ≤ cardinal (matrixSpace d n) := by
  intro n
  let μ := matrixSpace d n
  let x := n*coeffSize d w
  let B := (16*x)^n
  have a := μ.mono (fun u => (B+1)*tooLarge w d n u) (fun u => 2*(sumEnergy w d n u)^n)
    (fun u => powerMark n _ x)
  rw [totalScale,totalScale] at a
  have b := Nat.le_trans a (Nat.mul_le_mul_left 2 (momentBound h n n (Nat.le_refl _)))
  have l := Nat.mul_le_mul_left (2^k) b
  rw [rotateProduct (2^k) (B+1),← Rank.reassoc 2,← Rank.reassoc (2^k) (2*_)] at l
  have q := Nat.le_trans l (Nat.mul_le_mul_right (cardinal μ)
    (Nat.le_trans (highFactor p x) (Nat.le_succ B)))
  exact Nat.le_of_mul_le_mul_left q (Nat.zero_lt_succ B)

#print axioms powerMark
#print axioms highFactor
#print axioms upperTail
end SatReview.Gen.Hist
