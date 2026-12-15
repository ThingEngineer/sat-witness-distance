import Directions
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {x y : Axis} {b : Box} {k : Nat}

def chargeAt (d : Input) (z : Word (owners d).length) (k t : Nat) :=
  localCost d z (evenScore d t) k
def diag (f : Nat → Nat) (b : Box) := f b.ul + f b.lr
def off (f : Nat → Nat) (b : Box) := f b.ur + f b.ll

theorem eitherLine (f : Nat → Nat) (b : Box)
    (h : (f b.ul = f b.ll ∧ f b.ur = f b.lr) ∨
         (f b.ul = f b.ur ∧ f b.ll = f b.lr)) : diag f b = off f b := by
  unfold diag off
  cases h with
  | inl a => rw [a.left,a.right,Nat.add_comm]
  | inr a => rw [a.left,a.right]

theorem cancelHelpers (o : LayoutOK d) (e : d.axes = [(x,y)])
    (z : Word (owners d).length) (h : Aligned (bitsUsed x) b)
    (lt : k < (secondAxis d x y).next) :
    diag (chargeAt d z k) b = off (chargeAt d z k) b := by
  have same (s t : Nat) (q : cutoff d ≤ k → evenScore d s k = evenScore d t k) :
      chargeAt d z k s = chargeAt d z k t :=
    sameCost z ((evenRoot o s).trans (evenRoot o t).symm) q
  apply eitherLine
  cases Nat.lt_or_ge k (converted d).next with
  | inl l =>
    rw [busStart] at l
    cases Nat.lt_or_ge k (cutoff d) with
    | inl m =>
      exact Or.inl ⟨same _ _ (fun g => False.elim (Nat.not_le_of_gt m g)),
        same _ _ (fun g => False.elim (Nat.not_le_of_gt m g))⟩
    | inr g =>
      cases Nat.le.dest g with
      | intro j eq =>
        rw [← eq] at l
        have jlt := Rank.cancelLt l
        have m (s t : Nat) (r : digit s j = digit t j) :
            chargeAt d z k s = chargeAt d z k t := by
          apply same
          intro _
          rw [← eq,evenConverted o _ _ jlt,evenConverted o _ _ jlt,r]
        cases Nat.lt_or_ge j (bitsUsed x) with
        | inl u => exact Or.inl ⟨m _ _ (h.west j u),m _ _ (h.east j u)⟩
        | inr u =>
          cases Nat.le.dest u with
          | intro n hn =>
            exact Or.inr ⟨m _ _ (by rw [← hn]; exact h.north n),
              m _ _ (by rw [← hn]; exact h.south n)⟩
  | inr g =>
    cases Nat.lt_or_ge k (firstAxis d x).next with
    | inl l =>
      exact Or.inl ⟨same _ _ (fun _ => (firstMatch o e h.west).left _ g l),
        same _ _ (fun _ => (firstMatch o e h.east).left _ g l)⟩
    | inr u =>
      exact Or.inr ⟨same _ _ (fun _ => (secondMatch o e h.north).left _ u lt),
        same _ _ (fun _ => (secondMatch o e h.south).left _ u lt)⟩

#print axioms eitherLine
#print axioms cancelHelpers
end SatReview.Gen.Hist
