import TensorSearch
namespace SatReview.Gen.Hist
open Names
def dotN (m : Nat) (f g : Nat → Nat) := sumFirst (fun i => f i*g i) m
def normN (m : Nat) (f : Nat → Nat) := sumFirst (fun i => square (f i)) m

theorem sumProduct (m n : Nat) (f g : Nat → Nat) :
    sumFirst (fun i => sumFirst (fun j => f i*g j) n) m = sumFirst f m * sumFirst g n := by
  have e := sumCongr (fun i => sumFirst (fun j => f i*g j) n)
    (fun i => sumFirst g n*f i) m
    (fun i _ => (scaleSum g (f i) n).trans (Nat.mul_comm _ _))
  rw [e,scaleSum,Nat.mul_comm]

theorem dotPoint (a b c d : Nat) : 2*((a*b)*(c*d)) ≤ square a*square d + square c*square b := by
  have u := young (a*d) (c*b)
  unfold linear at u
  rw [Nat.mul_comm (c*b),← twiceN,sqScale,sqScale,mulPair a d c b,Nat.mul_comm d b,
    ← mulPair a b c d] at u
  exact u

theorem cauchyNat (m : Nat) (f g : Nat → Nat) :
    square (dotN m f g) ≤ normN m f * normN m g := by
  let A := fun i j => square (f i)*square (g j)
  let B := fun i => f i*g i
  have h : 2*square (dotN m f g) ≤ normN m f * normN m g + normN m f * normN m g := by
    have u : sumFirst (fun i => sumFirst (A i) m) m = normN m f * normN m g :=
      sumProduct m m (fun i => square (f i)) (fun j => square (g j))
    have v := (transpose A m m).symm.trans u
    have l : sumFirst (fun i => sumFirst (fun j => B i*B j) m) m = square (dotN m f g) :=
      sumProduct m m B B
    rw [← l,← scaleSum]
    have eq : normN m f * normN m g + normN m f * normN m g =
        sumFirst (fun i => sumFirst (A i) m + sumFirst (fun j => A j i) m) m := by
      rw [addSums,u,v]
    rw [eq]
    apply firstMono
    intro i _
    dsimp only
    rw [← scaleSum,← addSums]
    exact firstMono _ _ _ (fun j _ => dotPoint (f i) (g i) (f j) (g j))
  rw [← twiceN] at h
  exact Nat.le_of_mul_le_mul_left h (by decide)

#print axioms sumProduct
#print axioms dotPoint
#print axioms cauchyNat
end SatReview.Gen.Hist
