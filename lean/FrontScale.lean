import PolyAt
namespace SatReview.Gen.Hist
open Names
variable {D L r w : Nat} {q : Input}

theorem selectorScale (p : 0 < D) (h : r ≤ D) (t : PolyAt D 2 (L+L+2) (2^r)) :
    PolyAt D 58 (L+L+3) (selectorSize r) := by
  have u := atDegree p t (Nat.le_succ _)
  have v := atTimes (atFactor 9 t) (atUnit h)
  exact atPlus u (atPlus (atFactor 9 u) (atPlus (atConst p 1 _)
    (atPlus (atConst p 1 _) (atPlus v v))))

theorem mapScale (p : 0 < D) (g : w ≤ D) (h : r ≤ D) (t : PolyAt D 2 (L+L+2) (2^r)) :
    PolyAt D 172 (L+L+3) (mapRows w r) := by
  have a : 2 ≤ L+L+3 := Nat.le_trans (show 2 ≤ 3 from by decide) (Nat.le_add_left _ _)
  have b : 1 ≤ L+L+3 := Nat.le_trans (show 1 ≤ 2 from by decide) a
  have u := atDegree p (atTimes (atFactor 40 (atUnit g)) (atUnit g)) a
  have v := atDegree p (atFactor 9 (atUnit h)) b
  have z := atDegree p (atFactor 65 (atUnit g)) b
  exact atPlus u (atPlus (atPlus (selectorScale p h t) v) z)

theorem frontScale (p : 0 < D) (g : q.w ≤ D) (h : q.r ≤ D) (src : q.source.length ≤ D)
    (t : PolyAt D 2 (L+L+2) (2^q.r)) (maps : PolyAt D 2 11 q.maps.length) :
    PolyAt D 393 (L+L+14) (frontSize q) := by
  have l : 1 ≤ L+L+14 := Nat.le_trans (show 1 ≤ 14 from by decide) (Nat.le_add_left _ _)
  have le : q.extra+2 ≤ D := Nat.le_trans (Nat.le_succ _) g
  have a := atDegree p (atUnit le) l
  have b := atDegree p (atFactor 25 (atUnit g)) l
  have c := atTimes (mapScale p g h t) maps
  have e := atDegree p (atFactor 15 (atUnit src)) l
  have two := atConst p 2 (L+L+14)
  exact atPlus a (atPlus two (atPlus two (atPlus b (atPlus two
    (atPlus c (atPlus e two))))))

theorem mapCount {base : Input} (u : base.n ≤ D)
    (lt : q.maps.length < cap (D^10) base) : PolyAt D 2 11 q.maps.length := by
  have a := atPlus (atPower D 10) (atPower D 10)
  exact atLess (atTimes (atUnit u) a) (Nat.le_of_lt lt)

#print axioms selectorScale
#print axioms mapScale
#print axioms frontScale
#print axioms mapCount
end SatReview.Gen.Hist
