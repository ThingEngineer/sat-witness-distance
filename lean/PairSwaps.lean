import ProductSlices
namespace SatReview.Gen.Hist
open Names
variable {X : Type} {μ : CountSpace X}
abbrev DrawPair (X : Type) := (X × X) × Bool

def pairSpaceOf (μ : CountSpace X) := independent (independent μ μ) boolCount
def swapDraw (a : DrawPair X) : DrawPair X := ((a.fst.snd,a.fst.fst),!a.snd)
def turnDraw (i : Nat) := editSeq (@swapDraw X) i
def upper (w : X → Nat) (a : DrawPair X) :=
  if w a.fst.fst = w a.fst.snd then a.snd else decide (w a.fst.snd < w a.fst.fst)
def directionAt (w : Nat → X → Nat) (i : Nat) (v : Nat → DrawPair X) := upper (w i) (v i)

theorem symmetricDraw (s : swappable μ) : permutes (pairSpaceOf μ) swapDraw := by
  intro f
  have a := s _ μ (fun x y => f ((y,x),true) + f ((y,x),false))
  refine a.trans ?_
  apply totalEq μ
  intro x
  apply totalEq μ
  intro y
  exact Nat.add_comm _ _

theorem otherSide (w : X → Nat) (a : DrawPair X) : upper w (swapDraw a) = !(upper w a) := by
  cases a with
  | mk v r =>
    cases v with
    | mk x y =>
      dsimp only [upper,swapDraw]
      cases Nat.lt_or_ge (w x) (w y) with
      | inl l =>
        rw [if_neg (Nat.ne_of_lt l).symm,if_neg (Nat.ne_of_lt l),
          decide_eq_true l,decide_eq_false (fun t => Nat.not_le_of_gt t (Nat.le_of_lt l))]
        rfl
      | inr l =>
        cases Nat.lt_or_ge (w y) (w x) with
        | inl t =>
          rw [if_neg (Nat.ne_of_lt t),if_neg (Nat.ne_of_lt t).symm,
            decide_eq_false (fun e => Nat.not_le_of_gt e l),decide_eq_true t]
          rfl
        | inr t => rw [if_pos (Nat.le_antisymm l t),if_pos (Nat.le_antisymm t l)]

theorem fairDraws (s : swappable μ) (b : DrawPair X) (n : Nat) (w : Nat → X → Nat) :
    FairMoves (repeatCount (pairSpaceOf μ) b n) n turnDraw (directionAt w) := by
  refine ⟨fun i l => permuteEdit b (symmetricDraw s) n i l,?_,?_⟩
  · intro i _ v
    rw [directionAt,directionAt,turnDraw,editHere,otherSide]
  · intro i _ j l v
    rw [directionAt,directionAt,turnDraw,editAway _ _ _ _ (Nat.ne_of_lt l)]

def primary (v : Nat → DrawPair X) (i : Nat) := (v i).fst.fst
def withPrimary (f : (Nat → X) → Nat) (v : Nat → DrawPair X) := f (primary v)

theorem orderedDraws (n : Nat) (w : Nat → X → Nat) (f : (Nat → X) → Nat)
    (h : ∀ i, i < n → ∀ x y : Nat → X, (∀ j, j ≠ i → x j = y j) →
      w i (x i) ≤ w i (y i) → f x ≤ f y) :
    orderedBy (withPrimary f) turnDraw (directionAt w) n := by
  intro i hi v
  have a : ∀ j, j ≠ i → primary (turnDraw i v) j = primary v j := by
    intro j e
    rw [primary,primary,turnDraw,editAway _ _ _ _ e]
  have t : primary (turnDraw i v) i = (v i).fst.snd := by
    rw [primary,turnDraw,editHere]; rfl
  have r := h i hi _ _ a
  have l := h i hi _ _ (fun j e => (a j e).symm)
  rw [t] at r l
  rw [directionAt,upper]
  cases decEq (w i (v i).fst.fst) (w i (v i).fst.snd) with
  | isTrue e =>
    rw [if_pos e]
    cases (v i).snd
    · exact l (Nat.le_of_eq e)
    · exact r (Nat.le_of_eq e.symm)
  | isFalse e =>
    rw [if_neg e]
    cases Nat.lt_or_ge (w i (v i).fst.snd) (w i (v i).fst.fst) with
    | inl t => rw [decide_eq_true t]; exact r (Nat.le_of_lt t)
    | inr t => rw [decide_eq_false (fun u => Nat.not_le_of_gt u t)]; exact l t
#print axioms symmetricDraw
#print axioms otherSide
#print axioms fairDraws
#print axioms orderedDraws
end SatReview.Gen.Hist
