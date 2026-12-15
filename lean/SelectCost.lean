import SelectCount
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
-- Uniform envelope in the arithmetic workspace parameter u.
theorem arithmeticCost (u : Nat) : PolyAt (u+1) 791 2 (decisionTime u) := by
  have p := Nat.succ_pos u
  have t := atUnit (Nat.le_succ u)
  have o := atConst p 1 1
  have two := atPlus (atFactor 2 t) o
  have plus1 := atPlus t o
  have ad := atPlus (atPlus (atPlus (atFactor 4 t) (atConst p 3 1)) two)
    (atPlus (atFactor 2 (atUnit (Nat.le_refl (u+1)))) o)
  have loop := loopPoly p (atPlus ad o) t
  have re := atPlus (atPlus (atPlus plus1 two) two) two
  have lift {c x : Nat} (l : PolyAt (u+1) c 1 x) :=
    atDegree p l (show 1 ≤ 2 by decide)
  have stage0 := atPlus (lift t) (atPlus loop (lift re))
  have stages0 := atTimes stage0 (atConst p 8 0)
  have bump0 := atPlus (atConst p 2 1) (atPlus ad re)
  have ev := atPlus (lift bump0) stages0
  have rows := atPlus (atPlus (atPlus (atPlus (lift o) stages0) ev) ev) (lift o)
  have borrow0 := atPlus (atFactor 4 t) (atConst p 2 1)
  have dec := atPlus (atPlus o borrow0) o
  have finish := atPlus (atPlus (atPlus o plus1) plus1) o
  have compare0 := atPlus (atTimes dec t) (lift finish)
  have start := atPlus (atPlus plus1 two) t
  have th := atPlus (atPlus (atPlus (lift start) loop) (lift (atPlus plus1 plus1))) compare0
  exact atPlus rows th

def cap (L : Nat) := (factorWord L).length+54
def selectClock (L : Nat) : Clock := ⟨10+791*(cap L*cap L),2⟩

theorem sizeBound (y : Bits) :
    PolyAt (y.length+1) 2 1 ((counts y).fst+2+(counts y).snd) := by
  rw [Nat.add_right_comm]
  have v := Nat.add_le_add_right (itemsBound Phase.head y) 2
  have a : y.length+2 ≤ 2*(y.length+1) := by
    rw [Nat.mul_succ,Nat.mul_comm 2]
    exact Nat.add_le_add_right (by
      have t := Nat.mul_le_mul_left y.length (show 1 ≤ 2 by decide)
      rw [Nat.mul_one] at t
      exact t) _
  unfold PolyAt
  rw [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  exact Nat.le_trans v a

theorem widthBound (L : Nat) (y : Bits) :
    PolyAt (y.length+1) (cap L) 1 (widthCap L ((counts y).fst+2+(counts y).snd)+1) := by
  have p := Nat.succ_pos y.length
  have m := atTimes (sizeBound y) (atConst p 8 0)
  have o := atConst p 1 1
  have f := atPlus (atConst p 2 1) m
  have g := atPlus (atPlus f o) m
  have h := atPlus (atPlus (atPlus g o) m) o
  have z := atPlus (atPlus (atConst p (factorWord L).length 1) h) o
  exact z
#print axioms arithmeticCost
#print axioms sizeBound
#print axioms widthBound
end SatReview.Gen.Hist.VM.Selector
