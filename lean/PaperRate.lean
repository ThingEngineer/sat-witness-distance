import Scale
namespace SatReview.Gen.Hist
open Names
-- All hypothesis tests use integers. W denotes the sum of squares of
-- the terminal weights, and d is the sign-vector dimension.
structure PaperBounds (D d W g : Nat) (f : Nat → Nat) (bs : Nat → Box) (n : Nat) : Prop where
  large : 512 ≤ D^2
  dimension : 0 < d
  norm : square d ≤ W
  slack : 2*((2*D^2)*four g) ≤ d
  first : square n*W ≤ square ((2*D^2)*absTotal f bs n)
  second : sqTotal f bs n ≤ square (2*D^2)*(n*W)

theorem coefficients {D d W g n : Nat} {f : Nat → Nat} {bs : Nat → Box}
    (N : Nat) (np : 0 < n) (p : PaperBounds D d W g f bs n) :
    ∃ A C L, 8*square C ≤ D^10*L ∧ Moments N g A C L f bs n := by
  let x := 2*D^2
  have xp : 0 < x := Nat.mul_pos (Nat.zero_lt_succ _) (Nat.lt_of_lt_of_le (by decide) p.large)
  have wp : 0 < W := Nat.lt_of_lt_of_le (Nat.mul_pos p.dimension p.dimension) p.norm
  cases excess np xp p.dimension p.norm p.slack p.first with
  | intro Y hy =>
    let Q := square x*(n*W)
    have v : 0 < Q := Nat.mul_pos (Nat.mul_pos xp xp) (Nat.mul_pos np wp)
    refine ⟨_,_,_,rawSize ?_,rawCertificate N np hy.left v hy.right.left p.second⟩
    have h := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left (square x) hy.right.right)
    have s := Nat.mul_le_mul_right (square Y) (scaleFits D p.large)
    have eq : n*Q = square x * (square n*W) := by
      exact (rotateProduct n (square x) (n*W)).trans
        (congrArg (fun u => square x*u) (Rank.reassoc n n W).symm)
    rw [eq]
    rw [← Rank.reassoc (square x) (square (2*x)),← Rank.reassoc 8 _ (square Y)] at h
    exact Nat.le_trans h s

theorem paperRate {D d W g m n N : Nat} {f : Nat → Nat}
    (hm : 0 < m) (hn : 0 < n)
    (p : PaperBounds D d W g f (rectangle (m*n) n) ((m*n)*(m*n))) :
    2*(m*n) ≤ D^10 * farCount N g f 0 (m*n) := by
  have pos := Nat.mul_pos hm hn
  cases coefficients N (Nat.mul_pos pos pos) p with
  | intro A e => cases e with
    | intro C e => cases e with
      | intro L h => exact momentRate (rectBalance _ _ hm hn) h.right h.left

#print axioms coefficients
#print axioms paperRate
end SatReview.Gen.Hist
