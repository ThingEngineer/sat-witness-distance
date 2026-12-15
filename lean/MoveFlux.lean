import DriftBounds
namespace SatReview.Gen.Hist
open Names
variable {X : Type} {μ : CountSpace X} {n L : Nat} {flip : Nat → X → X} {d : Nat → X → Bool}
variable {f : X → Nat}

def movement (f : X → Nat) (flip : Nat → X → X) (k : Nat) (x : X) :=
  sumFirst (fun i => delta (f x) (f (flip i x))) k

theorem oneFlux (h : FairMoves μ n flip d) (o : orderedBy f flip d n)
    {i : Nat} (l : i < n) :
    2*μ.total f + μ.total (fun x => delta (f x) (f (flip i x))) =
      4*μ.total (fun x => f x * bit (d i x)) := by
  have e := totalEq μ _ _ (moveCost h o l)
  rw [μ.add,μ.add,h.uniform i l f,totalScale,μ.add,h.uniform i l (fun x => f x*bit (d i x)),
    ← twiceN,← twiceN,← Rank.reassoc] at e
  exact e

theorem moveFlux (h : FairMoves μ n flip d) (o : orderedBy f flip d n)
    (k : Nat) (l : k ≤ n) :
    2*k*μ.total f + μ.total (movement f flip k) =
      4*μ.total (fun x => f x * rises d k x) := by
  induction k with
  | zero =>
    have a : μ.total (fun x => f x * rises d 0 x) = 0 :=
      (totalEq μ _ _ (fun x => Nat.mul_zero (f x))).trans μ.zero
    have b : μ.total (movement f flip 0) = 0 := μ.zero
    rw [b,a,Nat.mul_zero,Nat.zero_mul]
  | succ k ih =>
    have eq {a b c e : Nat} (x : a = b) (y : c = e) : a+c = b+e := by rw [x,y]
    have z := eq (ih (Nat.le_of_succ_le l)) (oneFlux h o l)
    have e : μ.total (fun x => f x * rises d (k+1) x) =
        μ.total (fun x => f x*rises d k x) + μ.total (fun x => f x*bit (d k x)) := by
      rw [← μ.add]
      exact totalEq μ _ _ (fun x => Nat.mul_add _ _ _)
    have v : μ.total (movement f flip (k+1)) = μ.total (movement f flip k) +
        μ.total (fun x => delta (f x) (f (flip k x))) := μ.add _ _
    rw [swapPair,← Nat.mul_add,← Rank.addProduct,← Nat.mul_succ] at z
    rw [v,e]
    exact z

theorem pointFlux (f k a : Nat) (hf : f ≤ 2) :
    4*(f*a) ≤ 2*k*f + 4*(2*a-k) := by
  have l := Nat.mul_le_mul_left (2*f) (addExcess (2*a) k)
  rw [Nat.mul_add,mulPair,Nat.mul_comm (2*f) k,rotateProduct k 2,← Rank.reassoc 2 k] at l
  have r := Nat.mul_le_mul_right (2*a-k) (Nat.mul_le_mul_left 2 hf)
  exact Nat.le_trans l (Nat.add_le_add_left r _)

theorem totalFlux (h : FairMoves μ n flip d) (o : orderedBy f flip d n)
    (hf : ∀ x, f x ≤ 2) : μ.total (movement f flip n) ≤ 4*μ.total (drift d n) := by
  have v := μ.mono (fun x => 4*(f x*rises d n x))
    (fun x => 2*n*f x + 4*drift d n x) (fun x => pointFlux _ _ _ (hf x))
  rw [totalScale,μ.add,totalScale,totalScale,← moveFlux h o n (Nat.le_refl _)] at v
  exact plusCancel v
#print axioms oneFlux
#print axioms moveFlux
#print axioms pointFlux
#print axioms totalFlux
end SatReview.Gen.Hist
