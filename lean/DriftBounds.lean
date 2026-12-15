import FairSwaps
namespace SatReview.Gen.Hist
open Names
variable {X : Type} {μ : CountSpace X} {n L : Nat} {flip : Nat → X → X} {d : Nat → X → Bool}

theorem driftMoment (h : FairMoves μ n flip d) (k : Nat) (l : k ≤ n) :
    μ.total (fun x => square (drift d k x)) ≤ (4*k)*cardinal μ := by
  induction k with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_mul]
    exact Nat.le_of_eq μ.zero
  | succ k ih =>
    rw [Nat.mul_succ,Rank.addProduct]
    exact Nat.le_trans (driftStep h l) (Nat.add_le_add_right (ih (Nat.le_of_succ_le l)) _)

theorem fromMoment (g : X → Nat) {t : Nat} (pos : 0 < t)
    (u : μ.total (fun x => square (g x)) ≤ square t * cardinal μ) :
    μ.total g ≤ t * cardinal μ := by
  have h (x : X) : (2*t)*g x ≤ square t+square (g x) := by
    have y := young t (g x)
    rw [linear,Nat.mul_comm (g x),← twiceN,← Rank.reassoc] at y
    exact y
  have w := μ.mono _ _ h
  rw [totalScale,μ.add,totalConst] at w
  have a := Nat.le_trans w (Nat.add_le_add_left u _)
  rw [← twiceN,Rank.reassoc] at a
  have c := Nat.le_of_mul_le_mul_left a (by decide)
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans c (Nat.le_of_eq (Rank.reassoc t t _))) pos

theorem driftMean (h : FairMoves μ (square L) flip d) (p : 0 < L) :
    μ.total (drift d (square L)) ≤ 2*L*cardinal μ := by
  apply fromMoment _ (Nat.mul_pos (by decide) p)
  rw [sqScale]
  exact driftMoment h _ (Nat.le_refl _)

theorem driftEdge (a b : Nat) :
    a+b+delta a b = 2*(if a ≤ b then b else a) := by
  rw [twiceN]
  cases Nat.lt_or_ge b a with
  | inl v =>
    have e := widthSplit (Nat.le_of_lt v)
    rw [if_neg (Nat.not_le_of_gt v),(gapEq e).right,Nat.add_assoc,e]
  | inr v =>
    have e := widthSplit v
    rw [if_pos v,(gapEq e).left,Nat.add_right_comm,e]

def orderedBy (f : X → Nat) (flip : Nat → X → X) (d : Nat → X → Bool) (n : Nat) :=
  ∀ i, i < n → ∀ x, if d i x then f (flip i x) ≤ f x else f x ≤ f (flip i x)

theorem moveCost {f : X → Nat} (h : FairMoves μ n flip d)
    (o : orderedBy f flip d n) {i : Nat} (l : i < n) (x : X) :
    f x + f (flip i x) + delta (f x) (f (flip i x)) =
      2*(f x * bit (d i x) + f (flip i x)*bit (d i (flip i x))) := by
  rw [driftEdge,h.opposite i l]
  have u := o i l x
  cases a : d i x with
  | false =>
    rw [a,if_neg (by decide : ¬ false = true)] at u
    rw [if_pos u,show bit false = 0 from rfl,show bit (!false) = 1 from rfl,
        Nat.mul_zero,Nat.mul_one,Nat.zero_add]
  | true =>
    rw [a,if_pos rfl] at u
    rw [show bit true = 1 from rfl,show bit (!true) = 0 from rfl,Nat.mul_one,Nat.mul_zero,Nat.add_zero]
    cases Nat.lt_or_ge (f (flip i x)) (f x) with
    | inl t => rw [if_neg (Nat.not_le_of_gt t)]
    | inr t => rw [if_pos t,Nat.le_antisymm u t]
#print axioms driftMoment
#print axioms fromMoment
#print axioms driftMean
#print axioms driftEdge
#print axioms moveCost
end SatReview.Gen.Hist
