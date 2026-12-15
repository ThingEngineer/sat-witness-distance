import AxisScale
namespace SatReview.Gen.Hist
open Names
variable {D L s h : Nat} {x : Axis} {d : Input} {b : Block}

theorem slotBudget (e : d.axes = [(x,x)]) :
    (owners d).length ≤
      6*(frontSize d+scoreSize d.r x x)+tensorWidth x*tensorWidth x+1 := by
  have r := recordSplit d
  have p : (back d).rows.length ≤ scoreSize d.r x x := by
    unfold back
    rw [e]
    exact scoreRows _ _ _ _ _
  have q : (record d).value.length = tensorWidth x*tensorWidth x := by
    rw [(scoreSplit e).right.left,lenSignals]
    unfold tiles
    rw [(patchSize _ _ _).right]
    unfold firstAxis secondAxis
    rw [outputWidth,outputWidth]
    rfl
  have l : sigma (record d).value ≤ 1 := by
    cases spareChoice (record d).value with
    | inl a => rw [a]; decide
    | inr a => exact Nat.le_of_eq a
  rw [totalPositions,r.left,rowLen,q]
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.add_le_add (frontRows _ _) p)) _) l

theorem scoreScale (p : 0 < D) (fit : d.r ≤ D)
    (a : PolyAt D 38 (L+L+2) (axisSize x)) (t : tensorWidth x = D^L) :
    PolyAt D 87 (L+L+2) (scoreSize d.r x x) := by
  have v := atUnit (Nat.le_trans (Nat.sub_le d.r 1) fit)
  have l : 1 ≤ L+L+2 := Nat.le_trans (show 1 ≤ 2 from by decide) (Nat.le_add_left _ _)
  have z := atDegree p (atFactor 5 v) l
  have r := atLess (atPower D L) (Nat.le_of_eq t)
  have g := atDegree p (atFactor 6 (atTimes r r)) (Nat.le_add_right (L+L) 2)
  exact atPlus z (atPlus a (atPlus a g))

theorem physicalScale (p : 1048576 ≤ D) (e : d.axes = [(x,x)]) (fit : d.r ≤ D)
    (f : PolyAt D 393 (L+L+14) (frontSize d))
    (a : PolyAt D 38 (L+L+2) (axisSize x)) (t : tensorWidth x = D^L) :
    (owners d).length ≤ D^(L+L+16) := by
  have g := Nat.lt_of_lt_of_le (show 0 < 1048576 from by decide) p
  have r := atLess (atPower D L) (Nat.le_of_eq t)
  have u := atDegree g (scoreScale (d:=d) g fit a t)
    (Nat.add_le_add_left (show 2 ≤ 14 from by decide) (L+L))
  have v := atDegree g (atTimes r r) (Nat.le_add_right (L+L) 14)
  have w := atLess (atPlus (atPlus (atFactor 6 (atPlus f u)) v)
    (atConst g 1 _)) (slotBudget e)
  have z := atBound w (Nat.le_trans (show 2882 ≤ 1048576 from by decide) p)
  exact Nat.le_trans z (Nat.pow_le_pow_of_le_right g (Nat.le_succ _))

#print axioms slotBudget
#print axioms scoreScale
#print axioms physicalScale
end SatReview.Gen.Hist
