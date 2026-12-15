import FrontScale
import Question
namespace SatReview.Gen.Hist
open Names
variable {s L h D : Nat} {b : Block}

theorem baseScale (s : Nat) (hp : 0 < h) : 2^s ≤ (2^s)^h :=
  Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
    (Nat.pow_le_pow_of_le_right (powPos s) hp)

theorem depthScale (s h : Nat) (sp : 0 < s) : h ≤ (2^s)^h := by
  have e := Nat.mul_le_mul_right h sp
  rw [Nat.one_mul] at e
  rw [powerRepeat]
  exact Nat.le_trans e (Nat.le_trans (Nat.le_succ _) (powerLower _))

theorem blockRowsBase (r : SizedBlock b s L) : 2^b.width ≤ (2^s)^L * 2^s := by
  have e := powMono r.width
  rw [powerSum,← powerRepeat] at e
  exact e

theorem periodScale (r : SizedBlock b s L) (h : Nat) :
    PolyAt ((2^s)^h) 2 (L+L+2) (2^pairLength (repeated b h)) := by
  let D := (2^s)^h
  have u : 2^bitsUsed (repeated b h) ≤ D^(L+1) := by
    rw [(repeatShape b h).right.right,← powerRepeat]
    have e := Nat.pow_le_pow_of_le_left (blockRowsBase r) h
    rw [powerTimes,powerRepeat (2^s) L h,Nat.mul_comm L h,← powerRepeat (2^s) h L] at e
    rw [Nat.pow_succ]
    exact e
  have a := atLess (atPower D (L+1)) u
  have g := atFactor 2 (atTimes a a)
  rw [Nat.add_right_comm L 1 (L+1),← Nat.add_assoc] at g
  unfold pairLength
  rw [powJoin,powJoin]
  exact g

theorem fixedScale (p : 0 < D) (lp : 1 ≤ L) (r : SizedBlock b s L)
    (c : 2^s ≤ D) (w : b.width ≤ D) : PolyAt D 10 (L+L+1) (fixedSize b) := by
  have u := Nat.pow_le_pow_of_le_left c L
  have v := atLess (atPower D L) (Nat.le_trans (Nat.le_of_eq r.cols) u)
  have a := atDegree p (atUnit w) lp
  have g := atPlus (atFactor 7 a) (atFactor 2 v)
  have e := Nat.le_trans (Nat.le_of_eq r.rows)
    (Nat.le_trans (blockRowsBase r) (Nat.mul_le_mul u c))
  rw [← Nat.pow_succ] at e
  have j := atTimes g (atLess (atPower D (L+1)) e)
  rw [← Nat.add_assoc] at j
  exact atPlus (atDegree p v (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))) j

theorem axisRepeatBound (b : Block) (n d : Nat) (l : ∀ j, j ≤ n → (blockWidth b)^j ≤ d) :
    axisSize (repeated b n) ≤ (fixedSize b+28*d)*n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have q := (repeatShape b (n+1)).right.left
    rw [repeated] at q
    rw [repeated,axisSize,q,Nat.mul_succ,Nat.add_comm (_*n),Nat.add_assoc (fixedSize b),
      Nat.add_comm (28*d)]
    exact Nat.add_le_add_left (Nat.add_le_add
      (ih (fun j u => l j (Nat.le_trans u (Nat.le_succ _))))
      (Nat.mul_le_mul_left _ (l _ (Nat.le_refl _)))) _

theorem axisScale (r : SizedBlock b s L) (hp : 0 < h) (sp : 0 < s) (lp : 1 ≤ L)
    (w : b.width ≤ (2^s)^h) :
    PolyAt ((2^s)^h) 38 (L+L+2) (axisSize (repeated b h)) := by
  let D := (2^s)^h
  have p := powerPositive (powPos s) h
  have f := fixedScale p lp r (baseScale s hp) w
  have l : L ≤ L+L+1 := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)
  have g := atDegree p (atFactor 28 (atPower D L)) l
  apply atLess (atTimes (atPlus f g) (atUnit (depthScale s h sp)))
  apply axisRepeatBound
  intro j hj
  have q : 0 < blockWidth b := r.passed.left
  have v := Nat.pow_le_pow_of_le_right q hj
  rw [← (repeatShape b h).right.left,repeatDimension r] at v
  exact v

#print axioms baseScale
#print axioms depthScale
#print axioms blockRowsBase
#print axioms periodScale
#print axioms fixedScale
#print axioms axisRepeatBound
#print axioms axisScale
end SatReview.Gen.Hist
