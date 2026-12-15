import FiniteTest
namespace SatReview.Gen.Hist
open Names
variable {X : SignTable} {d n : Nat}

def pairedRows (X : SignTable) (n d : Nat) :=
  ∀ j t, j < d → t < n → X j (n+t) = !(X j t)

theorem pairedFair (p : pairedRows X n d) (j : Nat) (l : j < d) :
    fair (n+n) (X j) := by
  unfold fair
  rw [breakSum,← addSums]
  have h : sumFirst (fun i => bit (X j i)+bit (X j (n+i))) n = n := by
    refine Eq.trans ?_ ((addConst 1 n).trans (Nat.mul_one _))
    apply sumCongr
    intro i hi
    rw [p j i l hi]
    cases X j i <;> rfl
  rw [h,twiceN]

theorem pairedValue (p : pairedRows X n d) (w : Coeff) (t : Nat) (l : t < n) :
    projection X d w (n+t) = projection X d w t := by
  have e (b : Bool) : projectSide X d w (n+t) b = projectSide X d w t (!b) := by
    apply sumCongr
    intro i hi
    dsimp only
    rw [p i t hi l]
    cases b <;> cases X i t <;> rfl
  unfold projection
  rw [e,e]
  exact deltaSwap _ _

theorem pairedSum (p : pairedRows X n d) (w : Coeff) (f : Nat → Nat) :
    sumFirst (fun i => f (projection X d w i)) (n+n) =
    2*sumFirst (fun i => f (projection X d w i)) n := by
  rw [breakSum,twiceN]
  exact congrArg (fun u => sumFirst (fun i => f (projection X d w i)) n + u)
    (sumCongr _ _ _ (fun i l => congrArg f (pairedValue p w i l)))

theorem pairedTest (p : pairedRows X n d) (h : netTest X n d) : netTest X (n+n) d := by
  intro w hw
  have a := h w hw
  constructor
  · rw [pairedSum p w (isHit (coeffSize d w)),rotateProduct 16,← twiceN n]
    exact Nat.mul_le_mul_left _ a.left
  · unfold normN
    rw [pairedSum p w square,← twiceN n,Rank.reassoc,rotateProduct 16]
    exact Nat.mul_le_mul_left _ a.right

def testedBlock (b : Block) :=
  0 < blockWidth b ∧ ∃ n, 2^b.width = n+n ∧
    pairedRows (blockEntry b) n (blockWidth b) ∧ netTest (blockEntry b) n (blockWidth b)

theorem certifiedBlock {b : Block} (h : testedBlock b) : blockBound 100 b ∧ centeredHead [b] := by
  cases h.right with
  | intro n u =>
    have f := netFrame h.left (netPass (pairedTest u.right.left u.right.right))
    rw [← u.left] at f
    refine ⟨f,?_⟩
    intro i hi
    rw [u.left]
    exact pairedFair u.right.left i hi

#print axioms pairedFair
#print axioms pairedValue
#print axioms pairedSum
#print axioms pairedTest
#print axioms certifiedBlock
end SatReview.Gen.Hist
