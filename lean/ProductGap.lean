import SmallBall
namespace SatReview.Gen.Hist
open Names
variable {X : Type} {μ : CountSpace X} {H K gap n L : Nat}
    {w : Nat → X → Nat} {f : (Nat → X) → Nat}

theorem separationMean {q g : X → Nat} (m : 0 < cardinal μ)
    (h : spread μ q gap H)
    (z : ∀ x y, g x = 1 → g y = 1 → delta (q x) (q y) ≤ gap) (a : X) :
    cardinal μ * middleBit (g a) ≤
      (H*2)*μ.total (fun b => delta (g a) (g b)) := by
  cases decEq (g a) 1 with
  | isFalse t =>
    rw [middleBit,decide_eq_false t,show bit false = 0 from rfl,Nat.mul_zero]
    exact Nat.zero_le _
  | isTrue t =>
    have e := μ.mono _ _ (fun x => μ.mono _ _ (fun y => separatePoint z x y))
    rw [twoCopies μ (fun b => delta 1 (g b))] at e
    have v := Nat.le_trans h (Nat.mul_le_mul_left _ e)
    rw [rotateProduct H] at v
    rw [t,show middleBit 1 = 1 from rfl,Nat.mul_one,Rank.reassoc]
    exact Nat.le_of_mul_le_mul_left v m

def narrowSlices (gap n : Nat) (w : Nat → X → Nat) (f : (Nat → X) → Nat) :=
  ∀ i, i < n → ∀ G : X → Nat → X, sliceAt i G →
    ∀ x y, f (G x) = 1 → f (G y) = 1 → delta (w i x) (w i y) ≤ gap

theorem fromSpread (m : 0 < cardinal μ) (h : ∀ i, i < n → spread μ (w i) gap H)
    (z : narrowSlices gap n w f) : pieceGap μ n (H*2) f := by
  intro i hi G u
  rw [← totalScale,← totalScale]
  exact μ.mono _ _ (fun a => separationMean (g := fun x => f (G x)) m (h i hi) (z i hi G u) a)

theorem productGap (s : swappable μ) (m : 0 < cardinal μ) (b : X)
    (o : monotoneBlocks (square L) w f) (h : ∀ i, i < square L → spread μ (w i) gap H)
    (z : narrowSlices gap (square L) w f)
    (size : K*(H*2)*8 ≤ L) (l : 0 < L) (hf : ∀ x, f x ≤ 2) :
    K*(repeatCount μ b (square L)).total (fun x => middleBit (f x)) ≤
      cardinal (repeatCount μ b (square L)) :=
  independentSmallBall s m b o (fromSpread m h z) size l hf
#print axioms separationMean
#print axioms fromSpread
#print axioms productGap
end SatReview.Gen.Hist
