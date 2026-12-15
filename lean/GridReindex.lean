import VoteRectangle
namespace SatReview.Gen.Hist.Walsh
open Names
def gridTotalN (m n : Nat) (f : Nat → Nat → Nat → Nat → Nat) :=
  sumFirst (fun r => sumFirst (fun s => sumFirst (fun a => sumFirst (f r s a) n) n) m) m

theorem byRows (m n : Nat) (f : Nat → Nat → Nat) :
    sumFirst (fun i => sumFirst (f i) (m*n)) (m*n) =
      gridTotalN m n (fun r s a b => f (r*n+a) (s*n+b)) := by
  rw [gridSum]
  apply sumCongr
  intro r _
  let g := fun a s => sumFirst (fun b => f (r*n+a) (s*n+b)) n
  have h := sumCongr (fun a => sumFirst (f (r*n+a)) (m*n))
    (fun a => sumFirst (g a) m) n (fun a _ => gridSum (f (r*n+a)) m n)
  exact h.trans (transpose g n m)

theorem rectSum {m n : Nat} (pm : 0 < m) (pn : 0 < n) (F : Box → Nat) :
    sumFirst (fun k => F (rectangle (m*n) n k)) ((m*n)*(m*n)) =
      gridTotalN m n (fun r s a b => F (corners n r s a b)) := by
  let f := fun i j => F ⟨i,mix n i j,mix n j i,j⟩
  refine (quotientSum f (m*n) (m*n) (Nat.mul_pos pm pn)).trans ((byRows m n f).trans ?_)
  apply sumCongr
  intro r _
  apply sumCongr
  intro s _
  apply sumCongr
  intro a l
  apply sumCongr
  intro b k
  exact congrArg F (cornerAt r s l k)

theorem pairSum {m n : Nat} (pm : 0 < m) (pn : 0 < n) (F : Nat → Nat → Nat → Nat → Nat) :
    sumFirst (fun u => sumFirst (fun v => F (u/m) (u%m) (v/n) (v%n)) (n*n)) (m*m) =
      gridTotalN m n F := by
  let f := fun u => sumFirst (fun a => sumFirst (F (u/m) (u%m) a) n) n
  refine (sumCongr _ f (m*m) (fun u _ => quotientSum (F (u/m) (u%m)) n n pn)).trans ?_
  exact quotientSum (fun r s => sumFirst (fun a => sumFirst (F r s a) n) n) m m pm

theorem transferGrid {m n c : Nat} (pm : 0 < m) (pn : 0 < n)
    (F : Nat → Nat → Nat → Nat → Nat) (G : Box → Nat)
    (h : ∀ r s a b, a < n → b < n → F r s a b = c*G (corners n r s a b)) :
    sumFirst (fun u => sumFirst (fun v => F (u/m) (u%m) (v/n) (v%n)) (n*n)) (m*m) =
      c * sumFirst (fun k => G (rectangle (m*n) n k)) ((m*n)*(m*n)) := by
  rw [pairSum pm pn,rectSum pm pn]
  unfold gridTotalN
  rw [← scaleSum]
  apply sumCongr
  intro r _
  rw [← scaleSum]
  apply sumCongr
  intro s _
  rw [← scaleSum]
  apply sumCongr
  intro a l
  rw [← scaleSum]
  exact sumCongr _ _ _ (fun b k => h r s a b l k)
#print axioms byRows
#print axioms rectSum
#print axioms pairSum
#print axioms transferGrid
end SatReview.Gen.Hist.Walsh
