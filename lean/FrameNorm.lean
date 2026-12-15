import ProductNorm
namespace SatReview.Gen.Hist
open Names
abbrev Coeff := Nat → Bool → Nat
abbrev SignTable := Nat → Nat → Bool

def coeffSize (d : Nat) (w : Coeff) :=
  normN d (fun i => delta (w i true) (w i false))

def projectSide (X : SignTable) (d : Nat) (w : Coeff) (t : Nat) (b : Bool) :=
  sumFirst (fun i => w i (b == X i t)) d

def projection (X : SignTable) (d : Nat) (w : Coeff) (t : Nat) :=
  delta (projectSide X d w t true) (projectSide X d w t false)

def frameBound (C n d : Nat) (X : SignTable) :=
  ∀ w, Band C n (coeffSize d w) (projection X d w)

def nestedProjection (X Y : SignTable) (d e : Nat) (w : VoteMatrix) (j r : Nat) :=
  projection X d (fun i => projectSide Y e (w i) j) r

def matrixSize (d e : Nat) (w : VoteMatrix) :=
  sumFirst (fun i => coeffSize e (w i)) d

theorem nestedBand {X Y : SignTable} {A B n m d e : Nat}
    (x : frameBound A n d X) (y : frameBound B m e Y) (w : VoteMatrix)
    (F : Nat → Nat) (eq : ∀ j r, j < m → r < n → F (j*n+r) = nestedProjection X Y d e w j r) :
    Band (A*B) (m*n) (matrixSize d e w) F := by
  let z := fun j i => projection Y e (w i) j
  let f := nestedProjection X Y d e w
  have p (i : Nat) (_ : i < d) : Band B m (coeffSize e (w i)) (fun j => z j i) := y (w i)
  have q (j : Nat) (_ : j < m) : Band A n (normN d (z j)) (f j) :=
    x (fun i => projectSide Y e (w i) j)
  constructor
  · have s : sumFirst F (m*n) = sumFirst (fun j => sumFirst (f j) n) m := by
      rw [gridSum]
      exact sumCongr _ _ _ (fun j hj => sumCongr _ _ _ (fun r hr => eq j r hj hr))
    rw [s]
    exact productLower p q
  · have s : normN (m*n) F = sumFirst (fun j => normN n (f j)) m := by
      unfold normN
      rw [gridSum]
      exact sumCongr _ _ _ (fun j hj => sumCongr _ _ _ (fun r hr => congrArg square (eq j r hj hr)))
    rw [s]
    exact productUpper p q

#print axioms nestedBand
end SatReview.Gen.Hist
