import AffineClock
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
def frameCap (c : Clock) (k : Nat) :=
  6+(6+((1+(4*c.factor+1))+(6+(2+(2+(2+(2+(2+distance (zeros k))))))))) + 4*903

def physicalClock (c : Clock) (k : Nat) : Clock :=
  let f := frameCap c k
  ⟨(f+2+f)*903,(c.power+4)+4⟩

theorem framePoly {D l e f : Nat} {x : Bits} {r : Bank} (p : 0 < D)
    (h : PolyAt D e l x.length) (g : PolyAt D f l (distance r)) :
    PolyAt D ((1+(4*e+1))+f) l (distance (x::r)) :=
  atPlus (atPlus (atConst p 1 l) (atPlus (atFactor 4 h) (atConst p 1 l))) g

theorem bankPoly (c : Clock) (k : Nat) (x a b : Bits) (j : Nat) (l : j ≤ leading x)
    (h : a.length ≤ lengthFor x j) (u : b.length ≤ c.bound x.length) :
    fits (frameCap c k * (x.length+1)^(c.power+4))
      (sliced 0 x a b j (zeros (k+3))) (queryClock.bound x.length) := by
  have p := Nat.succ_pos x.length
  have t := Nat.le_add_left 4 c.power
  have e := Nat.le_trans (show 1 ≤ 4 by decide) t
  have s := atDegree p (atUnit (Nat.le_succ x.length)) e
  have z : PolyAt (x.length+1) 1 2 a.length := Nat.le_trans h (queryParts l).left
  have y : PolyAt (x.length+1) c.factor c.power b.length := u
  have v : PolyAt (x.length+1) 1 1 (tally j).length := by
    rw [tallyLen]
    exact atUnit (Nat.le_trans l (Nat.le_trans (leadingLe x) (Nat.le_succ _)))
  have o : PolyAt (x.length+1) 0 (c.power+4) ([] : Bits).length := atConst p 0 _
  have d := atConst p (distance (zeros k)) (c.power+4)
  have a0 := framePoly p o (framePoly p o (framePoly p o (framePoly p o (framePoly p o d))))
  have a1 := framePoly p (atDegree p v e) a0
  have a2 := framePoly p (atDegree p y (Nat.le_add_right _ 4)) a1
  have a3 := framePoly p (atDegree p z (Nat.le_trans (show 2 ≤ 4 by decide) t)) a2
  have m : PolyAt (x.length+1) 903 4 (queryClock.bound x.length) := Nat.le_refl _
  exact atPlus (framePoly p s a3) (atFactor 4 (atDegree p m t))
#print axioms framePoly
#print axioms bankPoly
end SatReview.Gen.Hist.VM.Aff
