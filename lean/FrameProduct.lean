import FrameNorm
namespace SatReview.Gen.Hist
open Names
variable {X Y G : SignTable} {A B n m d e : Nat}

def FactorOrder (X Y G : SignTable) (n m d e : Nat) :=
  ∀ i k j r, i < d → k < e → j < m → r < n →
    G (i*e+k) (j*n+r) = (X i r == Y k j)

theorem frameProduct (x : frameBound A n d X) (y : frameBound B m e Y)
    (h : FactorOrder X Y G n m d e) : frameBound (A*B) (m*n) (d*e) G := by
  intro w
  let v : VoteMatrix := fun i k => w (i*e+k)
  have l : coeffSize (d*e) w = matrixSize d e v := by
    unfold coeffSize normN
    rw [gridSum]
    rfl
  rw [l]
  apply nestedBand x y
  intro j r hj hr
  have u (b : Bool) : projectSide G (d*e) w (j*n+r) b =
      projectSide X d (fun i => projectSide Y e (v i) j) r b := by
    unfold projectSide
    rw [gridSum]
    apply sumCongr
    intro i hi
    apply sumCongr
    intro k hk
    have s (a c : Bool) : (b == (a == c)) = ((b == a) == c) := by
      cases b <;> cases a <;> cases c <;> rfl
    dsimp only
    rw [h i k j r hi hk hj hr,s]
  unfold projection
  rw [u,u]
  rfl

theorem emptyFrame : frameBound 1 1 1 (tensorEntry []) := by
  intro w
  let a := delta (w 0 true) (w 0 false)
  have p : projection (tensorEntry []) 1 w 0 = a := by
    unfold projection projectSide
    have one (f : Nat → Nat) : sumFirst f 1 = f 0 := Nat.zero_add _
    rw [one,one]
    rfl
  have one (f : Nat → Nat) : sumFirst f 1 = f 0 := Nat.zero_add _
  have k : coeffSize 1 w = square a := one _
  constructor
  · rw [one,p,k,Nat.one_mul]
    exact Nat.le_of_eq (Nat.one_mul _)
  · unfold normN
    rw [one,p,k,Nat.one_mul]
    exact Nat.le_of_eq (Nat.one_mul _).symm

#print axioms frameProduct
#print axioms emptyFrame
end SatReview.Gen.Hist
