import MoveFlux
namespace SatReview.Gen.Hist
open Names
variable {X : Type} {μ : CountSpace X} {n L : Nat} {flip : Nat → X → X} {d : Nat → X → Bool}
variable {f : X → Nat} {H K : Nat}
def changes (f : X → Nat) (flip : Nat → X → X) (i : Nat) (x : X) :=
  delta (f x) (f (flip i x))

theorem movementBound (h : FairMoves μ (square L) flip d)
    (o : orderedBy f flip d (square L)) (hf : ∀ x, f x ≤ 2) (l : 0 < L) :
    μ.total (movement f flip (square L)) ≤ (8*L)*cardinal μ := by
  have v := Nat.le_trans (totalFlux h o hf) (Nat.mul_le_mul_left 4 (driftMean h l))
  rw [← Rank.reassoc,← Rank.reassoc] at v
  exact v

theorem totalChange (μ : CountSpace X) (n : Nat) (f : X → Nat) (flip : Nat → X → X) :
    sumFirst (fun i => μ.total (changes f flip i)) n = μ.total (movement f flip n) :=
  (totalSum μ n (fun x i => changes f flip i x)).symm

theorem smallBySwaps (h : FairMoves μ (square L) flip d)
    (o : orderedBy f flip d (square L)) (hf : ∀ x, f x ≤ 2) (l : 0 < L)
    (size : K*H*8 ≤ L) (near : X → Nat)
    (e : ∀ i, i < square L → μ.total near ≤ H*μ.total (changes f flip i)) :
    K*μ.total near ≤ cardinal μ := by
  have v := firstMono (fun _ => μ.total near)
    (fun i => H*μ.total (changes f flip i)) (square L) e
  rw [addConst,scaleSum,totalChange] at v
  have r := Nat.le_trans v (Nat.mul_le_mul_left _ (movementBound h o hf l))
  have w := Nat.mul_le_mul_left K r
  rw [rotateProduct K (square L),← Rank.reassoc K,← Rank.reassoc (K*H),
    ← Rank.reassoc (K*H) 8] at w
  have t := Nat.le_trans w (Nat.mul_le_mul_right (cardinal μ) (Nat.mul_le_mul_right L size))
  exact Nat.le_of_mul_le_mul_left t (Nat.mul_pos l l)
#print axioms movementBound
#print axioms totalChange
#print axioms smallBySwaps
end SatReview.Gen.Hist
