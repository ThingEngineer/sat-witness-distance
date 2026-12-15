import RandomWitness
namespace SatReview.Gen.Hist
open Names
def pairBudget : Pairs → Nat
  | [] => 0
  | (x,y)::ps => axisSize x + (axisSize y + (6*(tensorWidth x*tensorWidth y)+
      (pairBudget ps+0)))

def outputCount : Pairs → Nat
  | [] => 0
  | (x,y)::ps => tensorWidth x*tensorWidth y + outputCount ps

theorem pairsBudget (ps : Pairs) (xs : Signals) :
    boundedRows (terminals xs ps) (pairBudget ps) := by
  induction ps generalizing xs with
  | nil => exact fun _ => Nat.le_refl _
  | cons t ps ih =>
    cases t with
    | mk x y =>
      rw [terminals,pairBudget]
      apply bindValue (axisRows _ _)
      intro i
      apply bindValue (axisRows _ _)
      intro j
      apply bindRows
      · apply limitRows (terminalRows _ _)
        rw [outputWidth,outputWidth]
        exact Nat.le_refl _
      · intro a
        apply bindRows (ih _)
        exact fun _ _ => Nat.le_refl _

theorem countOutputs (ps : Pairs) (xs : Signals) (i : Nat) :
    (terminals xs ps i).value.length = outputCount ps := by
  induction ps generalizing xs i with
  | nil => rfl
  | cons t ps ih =>
    cases t with
    | mk x y =>
      let a := axisRun (xs.take (bitsUsed x)) x i
      let b := axisRun ((xs.drop (bitsUsed x)).take (bitsUsed y)) y a.next
      let c := patch a.value b.value b.next
      let e := terminals (xs.drop (bitsUsed x + bitsUsed y)) ps c.next
      have v : (terminals xs ((x,y)::ps) i).value = c.value ++ e.value := rfl
      have l : c.value.length = a.value.length*b.value.length := (patchSize _ _ _).right
      have fa : a.value.length = tensorWidth x := outputWidth _ _ _
      have fb : b.value.length = tensorWidth y := outputWidth _ _ _
      have r : e.value.length = outputCount ps := ih _ _
      rw [v,jointLength,l,fa,fb,r,outputCount]

theorem backRowsBound (d : Input) :
    (back d).rows.length ≤ 5*(d.r-1) + pairBudget d.axes := by
  have h (xs : Bus) (r : Nat) (ps : Pairs) :
      boundedRows (scoring xs r ps) (5*(r-1)+pairBudget ps) := by
    unfold scoring
    apply bindRows
    · apply stepRows
      exact fun _ _ _ => Nat.le_refl _
    · exact fun _ => pairsBudget _ _
  exact h _ _ _ _

theorem multiPositions (d : Input) :
    (owners d).length ≤
    6*(frontSize d + (5*(d.r-1) + pairBudget d.axes)) + outputCount d.axes + 1 := by
  have e : (record d).value.length = outputCount d.axes := by
    rw [(recordSplit d).right.right]
    exact countOutputs d.axes ((conversions (front d 1).value (d.r-1) (cutoff d)).value.reverse)
      (conversions (front d 1).value (d.r-1) (cutoff d)).next
  have l : sigma (record d).value ≤ 1 := by
    cases spareChoice (record d).value with
    | inl a => rw [a]; decide
    | inr a => exact Nat.le_of_eq a
  rw [totalPositions,(recordSplit d).left,rowLen,e]
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.add_le_add (frontRows _ _) (backRowsBound _))) _) l
#print axioms pairsBudget
#print axioms countOutputs
#print axioms backRowsBound
#print axioms multiPositions
end SatReview.Gen.Hist
