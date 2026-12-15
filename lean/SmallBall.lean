import SliceGap
namespace SatReview.Gen.Hist
open Names
variable {X : Type} {μ : CountSpace X} {L K H : Nat}
    {w : Nat → X → Nat} {f : (Nat → X) → Nat}

theorem independentSmallBall (s : swappable μ) (m : 0 < cardinal μ) (b : X)
    (o : monotoneBlocks (square L) w f) (p : pieceGap μ (square L) H f)
    (size : K*H*8 ≤ L) (l : 0 < L) (hf : ∀ x, f x ≤ 2) :
    K*(repeatCount μ b (square L)).total (fun x => middleBit (f x)) ≤
      cardinal (repeatCount μ b (square L)) := by
  let n := square L
  let g := fun x => middleBit (f x)
  have u := smallBySwaps (fairDraws s (diagonal b) n w)
    (orderedDraws n w f o) (fun v => hf _) l size (withPrimary g) (sliceMoves s o p b)
  have a : ∀ x y : Nat → X, (∀ j, x j = y j) → g x = g y :=
    fun x y h => congrArg middleBit (blockEq o (Nat.mul_pos l l) (fun j _ => h j) (h 0))
  have c := primaryAverage μ b n (fun _ => 1) (fun _ _ _ => rfl)
  have v : cardinal (repeatCount (pairSpaceOf μ) (diagonal b) n) =
      replica μ ^ n * cardinal (repeatCount μ b n) := c
  rw [primaryAverage μ b n g a,v,rotateProduct] at u
  exact Nat.le_of_mul_le_mul_left u (powerPositive (Nat.mul_pos (by decide) m) _)

def apart (gap a b : Nat) := bit (decide (gap < delta a b))

def spread (μ : CountSpace X) (w : X → Nat) (gap H : Nat) :=
  square (cardinal μ) ≤ H*μ.total (fun x => μ.total (fun y => apart gap (w x) (w y)))

theorem notMiddle {a : Nat} (h : a ≠ 1) : 1 ≤ delta 1 a := by
  cases Nat.eq_zero_or_pos (delta 1 a) with
  | inr p => exact p
  | inl p =>
    have t := deltaSplit 1 a
    rw [p] at t
    cases t with
    | inl e => exact False.elim (h e.symm)
    | inr e => exact False.elim (h e)

theorem separatePoint {gap : Nat} {w g : X → Nat}
    (z : ∀ x y, g x = 1 → g y = 1 → delta (w x) (w y) ≤ gap) (a b : X) :
    apart gap (w a) (w b) ≤ delta 1 (g a) + delta 1 (g b) := by
  have l : apart gap (w a) (w b) ≤ 1 := by
    unfold apart
    cases decide (gap < delta (w a) (w b)) <;> decide
  cases decEq (g a) 1 with
  | isFalse e => exact Nat.le_trans l (Nat.le_trans (notMiddle e) (Nat.le_add_right _ _))
  | isTrue e =>
    cases decEq (g b) 1 with
    | isFalse t => exact Nat.le_trans l (Nat.le_trans (notMiddle t) (Nat.le_add_left _ _))
    | isTrue t =>
      rw [apart,decide_eq_false (fun f => Nat.not_le_of_gt f (z _ _ e t))]
      exact Nat.zero_le _

theorem twoCopies (μ : CountSpace X) (g : X → Nat) :
    μ.total (fun a => μ.total (fun b => g a+g b)) = cardinal μ * (2*μ.total g) := by
  have e := totalEq μ (fun a => μ.total (fun b => g a + g b))
    (fun a => cardinal μ*g a + μ.total g) (by
      intro a
      dsimp only
      rw [μ.add,totalConst,Nat.mul_comm])
  rw [e,μ.add,totalScale,totalConst,Nat.mul_comm (μ.total g),← twiceN,rotateProduct]
#print axioms independentSmallBall
#print axioms notMiddle
#print axioms separatePoint
#print axioms twoCopies
end SatReview.Gen.Hist
