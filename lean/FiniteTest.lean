import NetFrame
namespace SatReview.Gen.Hist
open Names
def direction (d K : Nat) (w : Coeff) :=
  inBox d K w ∧ ∀ i, i < d → w i true = 0 ∨ w i false = 0

theorem pureDirection {d K : Nat} {w : Coeff} (h : inBox d K w) :
    direction d K (pureCoeff w) := by
  constructor
  · intro i l b
    exact Nat.le_trans (trimPair w i b).right (gapAtMost (h i l true) (h i l false))
  · intro i _
    unfold pureCoeff removePair
    cases Nat.lt_or_ge (w i false) (w i true) with
    | inl g => rw [if_neg (Nat.not_le_of_gt g)]; exact Or.inr (Nat.sub_self _)
    | inr g => rw [if_pos g]; exact Or.inl (Nat.sub_self _)

theorem pureNorm (w : Coeff) (d : Nat) : coeffSize d (pureCoeff w) = coeffSize d w := by
  apply sumCongr
  intro i _
  have e := deltaShift (pureCoeff w i true) (pureCoeff w i false) (removePair w i)
  rw [(trimPair w i true).left,(trimPair w i false).left] at e
  exact congrArg square e.symm

theorem pureProjection (X : SignTable) (d : Nat) (w : Coeff) (t : Nat) :
    projection X d (pureCoeff w) t = projection X d w t := by
  have eq (b : Bool) : projectSide X d w t b =
      projectSide X d (pureCoeff w) t b + sumFirst (removePair w) d := by
    unfold projectSide
    rw [← addSums]
    exact sumCongr _ _ _ (fun i _ => (trimPair w i _).left.symm)
  unfold projection
  rw [eq true,eq false,deltaShift]

def netTest (X : SignTable) (n d : Nat) :=
  ∀ w, direction d (1000*d) w →
    n ≤ 16*sumFirst (fun t => isHit (coeffSize d w) (projection X d w t)) n ∧
    normN n (projection X d w) ≤ 16*(n*coeffSize d w)

theorem netPass {X : SignTable} {n d : Nat} (h : netTest X n d) : netPassed X n d := by
  intro w hw
  have u := h _ (pureDirection hw)
  have p := hitSumBound _ _ _ u.left
  have q := u.right
  rw [pureNorm,sumCongr _ _ n (fun i _ => pureProjection X d w i)] at p
  have e : normN n (projection X d (pureCoeff w)) = normN n (projection X d w) :=
    sumCongr _ _ _ (fun i _ => congrArg square (pureProjection X d w i))
  rw [pureNorm,e] at q
  exact ⟨p,q⟩

#print axioms pureDirection
#print axioms pureNorm
#print axioms pureProjection
#print axioms netPass
end SatReview.Gen.Hist
