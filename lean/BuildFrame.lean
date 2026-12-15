import PassingMatrix
namespace SatReview.Gen.Hist
open Names
def parallelRows (X : SignTable) (n : Nat) : SignTable :=
  fun i t => if t < n then X i t else !(X i (t-n))

def tabulate (X : SignTable) (d b : Nat) : Block :=
  ⟨b,(List.range (2^b)).map (fun t => (List.range d).map (fun i => X i t))⟩

theorem mapRangeSize {α : Type} (n : Nat) (f : Nat → α) :
    ((List.range n).map f).length = n := by
  have h (xs : List Nat) : (xs.map f).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons _ xs ih => exact congrArg Nat.succ ih
  exact (h _).trans (rangeSize n)

theorem tabulated (X : SignTable) (d b : Nat) :
    let B := tabulate X d b
    B.rows.length = 2^b ∧ blockWidth B = d ∧
    ∀ i t, i < d → t < 2^b → blockEntry B i t = X i t := by
  let f := fun t => (List.range d).map (fun i => X i t)
  have e (t : Nat) (ht : t < 2^b) : (tabulate X d b).rows.getD t [] = f t :=
    rangeGet f [] _ [] t ht
  refine ⟨mapRangeSize _ f,?_,?_⟩
  · unfold blockWidth
    rw [e 0 (powPos _)]
    exact mapRangeSize _ _
  · intro i t hi ht
    have u : t%2^(tabulate X d b).width = t := Nat.mod_eq_of_lt ht
    unfold blockEntry
    rw [u,e t ht]
    exact rangeGet (fun j => X j t) false _ [] i hi

theorem testMove {X Y : SignTable} {d n : Nat} (h : netTest X n d)
    (eq : ∀ i t, i < d → t < n → Y i t = X i t) : netTest Y n d := by
  intro w g
  apply passTransport (X:=X) (w:=w) (h w g) rfl
  intro t ht
  have e (b : Bool) : projectSide X d w t b = projectSide Y d w t b := by
    apply sumCongr
    intro i hi
    dsimp only
    rw [eq _ _ hi ht]
  unfold projection
  rw [e,e]

theorem testedTable {X : SignTable} {d n b : Nat} (dp : 0 < d) (size : 2^b = n+n)
    (h : netTest X n d) : testedBlock (tabulate (parallelRows X n) d b) := by
  let B := tabulate (parallelRows X n) d b
  have r := tabulated (parallelRows X n) d b
  have u (i t : Nat) (hi : i < d) (ht : t < n) : blockEntry B i t = X i t := by
    have p := Nat.lt_of_lt_of_le ht (Nat.le_add_right n n)
    rw [← size] at p
    exact (r.right.right i t hi p).trans (if_pos ht)
  unfold testedBlock
  rw [r.right.left]
  refine ⟨dp,n,size,?_,testMove h u⟩
  intro i t hi ht
  have l : n+t < 2^b := by rw [size]; exact Nat.add_lt_add_left ht n
  have v := r.right.right i (n+t) hi l
  have g : ¬ n+t < n := fun e => Nat.not_le_of_gt e (Nat.le_add_right _ _)
  unfold parallelRows at v
  rw [if_neg g,Rank.subtractPrefix] at v
  exact v.trans (congrArg (fun z => !z) (u _ _ hi ht).symm)

theorem frameExists {d L k b : Nat} (dp : 0 < d) (l : 5000*d ≤ 2^L)
    (enough : d*L+1 < k) (size : 2^b = 64*k+64*k) :
    ∃ B : Block, B.width = b ∧ B.rows.length = 2^b ∧ blockWidth B = d ∧ testedBlock B := by
  have p := Nat.lt_trans (Nat.zero_lt_succ _) enough
  cases matrixExists p (matrixRoom dp l enough) with
  | intro X h =>
    have u := tabulated (parallelRows X (64*k)) d b
    exact ⟨tabulate (parallelRows X (64*k)) d b,rfl,u.left,u.right.left,testedTable dp size h⟩

theorem manuscriptFrame {d L j : Nat} (dp : 0 < d) (lp : 0 < L) (l : 5000*d ≤ 2^L)
    (budget : 512*d*L ≤ 2^j) :
    ∃ B : Block, B.width = j+1 ∧ B.rows.length = 2^(j+1) ∧
      blockWidth B = d ∧ testedBlock B ∧ blockBound 100 B ∧ centeredHead [B] := by
  have p := Nat.mul_pos dp lp
  rw [Rank.reassoc] at budget
  have j6 : 6 ≤ j := by
    cases Nat.lt_or_ge j 6 with
    | inr g => exact g
    | inl a =>
      have v := Nat.pow_le_pow_of_le_right (show 0 < 2 from by decide) (Nat.le_of_lt a)
      have w := Nat.mul_le_mul_left 512 p
      rw [Nat.mul_one] at w
      exact False.elim (Nat.not_le_of_gt (show 2^6 < 512 from by decide)
        (Nat.le_trans w (Nat.le_trans budget v)))
  let k := 2^(j-6)
  have eq : 64*k = 2^j := (powJoin 6 (j-6)).symm.trans
    (congrArg (fun a => 2^a) (widthSplit j6))
  rw [← eq] at budget
  have h : 8*(d*L) ≤ k := by
    have t : 64*(8*(d*L)) ≤ 64*k := by rw [← Rank.reassoc]; exact budget
    exact Nat.le_of_mul_le_mul_left t (by decide)
  have v : d*L+1 < k := by
    have u := Nat.add_le_add (Nat.le_refl (d*L)) (Nat.le_trans (Nat.le_refl 1) p)
    rw [← twiceN] at u
    exact Nat.lt_of_le_of_lt u (Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (show 2 < 8 from by decide) p) h)
  have size : 2^(j+1) = 64*k+64*k := by rw [eq,Nat.pow_succ,Nat.mul_comm _ 2,twiceN]
  cases frameExists dp l v size with
  | intro B t => exact ⟨B,t.left,t.right.left,t.right.right.left,t.right.right.right,
      certifiedBlock t.right.right.right⟩

#print axioms mapRangeSize
#print axioms tabulated
#print axioms testMove
#print axioms testedTable
#print axioms frameExists
#print axioms manuscriptFrame
end SatReview.Gen.Hist
