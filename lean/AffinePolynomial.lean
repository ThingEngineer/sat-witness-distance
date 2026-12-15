import AffineLength
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
variable {D c k e l x y n N J : Nat}

theorem loopPoly (p : 0 < D) (h : PolyAt D c k x) (g : PolyAt D e l y) :
    PolyAt D ((1+c+1)*e+1) (k+l) (loopCost x y) :=
  atPlus (atTimes (atPlus (atPlus (atConst p 1 k) h) (atConst p 1 k)) g) (atConst p 1 _)

theorem indexPoly (p : 0 < D) (h : PolyAt D 2 2 N) : PolyAt D 13 2 (indexCost N) :=
  let a := atConst p 1 2
  atPlus (atPlus (atPlus (atFactor 3 h) a) (atPlus (atFactor 2 h) a)) a

theorem rowPoly (p : 0 < D) (h : PolyAt D 2 2 N) (g : PolyAt D 1 1 n) :
    PolyAt D 254 3 (rowCost n N) := by
  have a := atConst p 1 2
  have b := atPlus a (atPlus a (atPlus (indexPoly p h) a))
  have pin := atPlus a (atPlus b a)
  have rule := atPlus a (atPlus b (atPlus b (atPlus b a)))
  have gate := atPlus (atPlus rule rule) (atPlus rule rule)
  have step := atPlus a (atPlus (atPlus a gate) a)
  have start := atPlus a (atPlus a (atPlus (atPlus a pin) a))
  have scan := atPlus (atFactor 5 g) (atConst p 3 1)
  have l : 2 ≤ 3 := by decide
  exact atPlus (atDegree p start l) (atPlus (atDegree p scan (show 1 ≤ 3 by decide))
    (atPlus (loopPoly p step g) (atDegree p pin l)))

theorem declarePoly (p : 0 < D) (h : PolyAt D 2 2 N) (g : PolyAt D 1 1 n)
    (i : PolyAt D 1 1 J) : PolyAt D 35 2 (declareCost n J N) := by
  have a := atConst p 1 1
  have scan := atPlus (atFactor 5 g) (atConst p 3 1)
  have count := loopPoly p (atPlus a (atPlus a scan)) i
  exact atPlus (atConst p 1 2) (atPlus (atDegree p scan (show 1 ≤ 2 by decide))
    (atPlus count (indexPoly p h)))
#print axioms loopPoly
#print axioms indexPoly
#print axioms rowPoly
#print axioms declarePoly
end SatReview.Gen.Hist.VM.Aff
