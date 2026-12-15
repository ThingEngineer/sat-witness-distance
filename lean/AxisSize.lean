import BlockSize
namespace SatReview.Gen.Hist
open Names
def axisSize : Axis → Nat
  | [] => 0
  | b::bs => fixedSize b + (axisSize bs + 28*tensorWidth (b::bs))

theorem tableLength (xs : Signals) (b : Block) (i : Nat) :
    (fixedTable xs b i).value.length = blockWidth b :=
  (freshBooleans i (b.rows.getD 0 [])).len

theorem outputWidth (bs : Axis) (xs : Signals) (i : Nat) :
    (axisRun xs bs i).value.length = tensorWidth bs := by
  induction bs generalizing xs i with
  | nil => rfl
  | cons b bs ih =>
    let p := fixedTable (xs.take b.width) b i
    cases bs with
    | nil => exact (tableLength (xs.take b.width) b i).trans (Nat.mul_one _).symm
    | cons c cs =>
      let q := axisRun (xs.drop b.width) (c::cs) p.next
      have e := (productPatch p.value q.value q.next).left
      have l : p.value.length = blockWidth b := tableLength _ _ _
      have r : q.value.length = tensorWidth (c::cs) := ih _ _
      rw [l,r] at e
      exact e

theorem axisRows (bs : Axis) (xs : Signals) : boundedRows (axisRun xs bs) (axisSize bs) := by
  induction bs generalizing xs with
  | nil => exact fun _ => Nat.le_refl _
  | cons b bs ih =>
    rw [axisRun,axisSize]
    apply bindValue (fixedRows b xs)
    intro i
    cases bs with
    | nil => exact fun _ => Nat.zero_le _
    | cons c cs =>
      rw [if_neg (show ¬ (c::cs).isEmpty = true from (show ¬ false = true from by decide))]
      apply bindValue (ih _)
      intro j
      apply limitRows (productRows _ _)
      rw [tableLength,outputWidth,tensorWidth]
      exact Nat.le_refl _

def scoreSize (r : Nat) (x y : Axis) :=
  5*(r-1) + (axisSize x + (axisSize y + (6*(tensorWidth x*tensorWidth y)+0)))

theorem scoreRows (rank : Bus) (r : Nat) (x y : Axis) :
    boundedRows (scoring rank r [(x,y)]) (scoreSize r x y) := by
  unfold scoring scoreSize
  apply bindRows
  · apply stepRows
    intro _ _ _
    exact Nat.le_refl 5
  intro a
  rw [terminals]
  apply bindValue (axisRows _ _)
  intro i
  apply bindValue (axisRows _ _)
  intro j
  apply bindRows
  · apply limitRows (terminalRows _ _)
    rw [outputWidth,outputWidth]
    exact Nat.le_refl _
  · intro _ _
    exact Nat.le_refl 0

#print axioms tableLength
#print axioms outputWidth
#print axioms axisRows
#print axioms scoreRows
end SatReview.Gen.Hist
