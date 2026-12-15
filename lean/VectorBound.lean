import GapMoment
namespace SatReview.Gen.Hist.Walsh
open Names
theorem timesNorm (c a b : Nat) :
    (c*square a)*(c*square b) = square (c*(a*b)) := by
  rw [mulPair,sqScale,sqScale]; rfl

theorem vectorBound (n d c : Nat) (f : Nat → Nat → Nat) (w : Nat → Nat)
    (h : ∀ i, i < d → normN n (f i) ≤ c*square (w i)) :
    sumFirst (fun t => square (sumFirst (fun i => f i t) d)) n ≤ c*square (sumFirst w d) := by
  let r := fun i j => dotN n (f i) (f j)
  have p (i j : Nat) (a : i < d) (b : j < d) : r i j ≤ c*(w i*w j) := by
    apply unSquare
    rw [← timesNorm]
    exact Nat.le_trans (cauchyNat _ _ _) (Nat.mul_le_mul (h i a) (h j b))
  have v : sumFirst (fun t => square (sumFirst (fun i => f i t) d)) n =
      sumFirst (fun i => sumFirst (r i) d) d := by
    let g := fun t i j => f i t*f j t
    have e (t : Nat) : square (sumFirst (fun i => f i t) d) =
        sumFirst (fun i => sumFirst (g t i) d) d :=
      (sumProduct d d (fun i => f i t) (fun i => f i t)).symm
    rw [sumCongr _ _ n (fun t _ => e t),transpose]
    apply sumCongr
    intro i _
    exact transpose (fun t j => g t i j) n d
  have eq : square (sumFirst w d) = sumFirst (fun i => sumFirst (fun j => w i*w j) d) d :=
    (sumProduct _ _ _ _).symm
  rw [v,eq,← scaleSum]
  apply firstMono
  intro i a
  dsimp only
  rw [← scaleSum]
  exact firstMono _ _ _ (fun j b => p i j a b)

def rowGap (Y : SignTable) (m e : Nat) (w : Nat → Nat → Z) (b i : Nat) :=
  gap m (form Y (w i) e) b

def massZ (d e : Nat) (w : Nat → Nat → Z) :=
  sumFirst (fun i => second e (w i)) d

theorem vectorMoments {m e : Nat} {Y : SignTable} (p : 0 < m) (a : fourWise m e Y)
    (d : Nat) (w : Nat → Nat → Z) :
    let S := fun b => second d (rowGap Y m e w b)
    sumFirst S (m*m) = 2*((m*m)*massZ d e w) ∧
    sumFirst (fun b => square (S b)) (m*m) ≤ 12*((m*m)*square (massZ d e w)) := by
  intro S
  let F := fun i b => energyZ (rowGap Y m e w b i)
  let W := fun i => second e (w i)
  have u := fun i => gapEstimate p a (w i)
  constructor
  · have t := transpose (fun b i => F i b) (m*m) d
    refine t.trans ?_
    have q := sumCongr (fun i => sumFirst (F i) (m*m)) (fun i => 2*((m*m)*W i)) d
      (fun i _ => (u i).left)
    rw [q,scaleSum,scaleSum]; rfl
  · rw [← Rank.reassoc]
    apply vectorBound (m*m) d (12*(m*m)) F W
    intro i _
    rw [Rank.reassoc]
    exact (u i).right
#print axioms timesNorm
#print axioms vectorBound
#print axioms vectorMoments
end SatReview.Gen.Hist.Walsh
