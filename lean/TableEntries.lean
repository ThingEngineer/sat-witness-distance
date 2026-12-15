import GreedyTable
namespace SatReview.Gen.Hist.Walsh
open Names
theorem maskMove {X Y : SignTable} {n d : Nat} (a : ∀ i t, i < d → t < n → Y i t = X i t)
    (ps : Pattern) (l : earlier d ps) : freqAt Y n ps = freqAt X n ps := by
  apply sumCongr
  intro t ht
  induction ps with
  | nil => rfl
  | cons ib ps ih =>
    cases ib with
    | mk i b =>
      rw [mask,mask,a i t l.left ht,ih l.right]

theorem moveFour {X Y : SignTable} {n d : Nat} (h : fourWise n d X)
    (a : ∀ i t, i < d → t < n → Y i t = X i t) : fourWise n d Y := by
  intro i hi ps l e
  have u : earlier d ps := by
    clear l
    induction ps with
    | nil => exact True.intro
    | cons ib ps ih => exact ⟨Nat.lt_trans e.left hi,ih e.right⟩
  rw [maskMove a ((i,true)::ps) ⟨hi,u⟩,maskMove a ((i,false)::ps) ⟨hi,u⟩]
  exact h i hi ps l e

def axis (k d : Nat) : Axis := [table k d]

theorem tableFacts (k d : Nat) :
    completeAxis (axis k d) ∧ bitsUsed (axis k d) = k ∧ tensorWidth (axis k d) = d := by
  have u := tabulated (codeTable k (codes k d)) d k
  refine ⟨⟨u.left,True.intro⟩,usedCons _ _,?_⟩
  exact (Nat.mul_one (blockWidth (table k d))).trans u.right.left

theorem tableIndependent {k d : Nat} (p : triples d < 2^k) : independentBlock (table k d) := by
  have u := tabulated (codeTable k (codes k d)) d k
  have s : blockWidth (table k d) = d := u.right.left
  unfold independentBlock
  rw [s]
  exact moveFour (independentTable p) u.right.right

theorem tableMoments {k d : Nat} (p : triples d < 2^k) :
    voteMoments (axis k d) (axis k d) :=
  fourWiseVotes (singleAxis (tableIndependent p)) (singleAxis (tableIndependent p))
#print axioms maskMove
#print axioms moveFour
#print axioms tableFacts
#print axioms tableIndependent
#print axioms tableMoments
end SatReview.Gen.Hist.Walsh
