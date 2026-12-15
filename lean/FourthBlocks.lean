import FourthTransfer
namespace SatReview.Gen.Hist
open Names
variable {p : Chance} {d : Input} {z : Word (owners d).length} {m n L N : Nat}
    {w : Nat → Nat → Nat}

theorem fourthBlocks (hm : 0 < m) (hn : 0 < n)
    (v : (m*n)^square L = 2^(d.r-1)) (e : matchesBand d z (m*n) L N w)
    (l : 0 < L) (s : markScale p*(72*2)*8 ≤ L)
    (h : ∀ i, i < square L → ∃ W, 0 < W ∧
      4*square (four (errorCap d + errorCap d)) ≤ W ∧
      sqTotal (w i) (rectangle (m*n) n) ((m*n)*(m*n)) = (m*n)*(m*n)*W ∧
      totalFourth (w i) (rectangle (m*n) n) ((m*n)*(m*n)) ≤ (m*n)*(m*n)*(9*square W)) :
    BlockCertificate p d z (addresses (m*n)) 0 L 72 N w := by
  apply concreteBlocks (Nat.mul_pos hm hn) v e l s
  intro i hi
  cases h i hi with
  | intro W t => exact spreadFourth hm hn t.left t.right.left t.right.right.left t.right.right.right
#print axioms fourthBlocks
end SatReview.Gen.Hist
