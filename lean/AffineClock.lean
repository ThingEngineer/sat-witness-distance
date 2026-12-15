import AffinePolynomial
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
def queryClock : Clock := ⟨903,4⟩
def packetClock : Clock := ⟨300,4⟩
variable {x a : Bits} {j : Nat}

theorem queryParts (l : j ≤ leading x) :
    PolyAt (x.length+1) 1 2 (lengthFor x j) ∧
    PolyAt (x.length+1) 299 4 (runningTime x j) := by
  have p := Nat.succ_pos x.length
  have g := atUnit (Nat.le_trans (leadingLe x) (Nat.le_succ _))
  have i := atUnit (Nat.succ_le_succ (Nat.le_trans l (leadingLe x)))
  have z := atTimes (atUnit (Nat.succ_le_succ (leadingLe x))) i
  have h : PolyAt (x.length+1) 2 2 (vars (leading x) (j+1)) := by
    rw [variables]
    exact atPlus (atDegree p g (show 1 ≤ 2 by decide)) z
  have count := declarePoly p h g i
  have rows := loopPoly p (rowPoly p h g) i
  have s := atUnit (Nat.le_succ x.length)
  have t := atConst p 1 1
  have copy := atPlus (atPlus (atFactor 3 s) t) (atPlus (atFactor 2 s) t)
  exact ⟨z,atPlus (atPlus (atDegree p count (show 2 ≤ 4 by decide)) rows)
    (atDegree p copy (show 1 ≤ 4 by decide))⟩

theorem queryBounds (l : j ≤ leading x) (h : a.length ≤ lengthFor x j) :
    (assembled x a (j+1)).length ≤ packetClock.bound x.length ∧
    actualBound x a j ≤ queryClock.bound x.length := by
  have p := Nat.succ_pos x.length
  have t := queryParts l
  have u : PolyAt (x.length+1) 1 2 a.length := Nat.le_trans h t.left
  have v := atPlus (atDegree p u (show 2 ≤ 4 by decide)) t.right
  have w : PolyAt (x.length+1) 300 4 (buffer x a (j+1)).length :=
    Nat.le_trans (bufferSize x a j h) v
  have g := atUnit (Nat.le_trans (leadingLe x) (Nat.le_succ _))
  have o := atConst p 1 4
  have r := atPlus (atPlus o (atPlus (atDegree p g (show 1 ≤ 4 by decide)) o))
    (atPlus (atFactor 2 w) o)
  exact ⟨Nat.le_trans (packetLength x a j h) v,atPlus t.right r⟩

theorem generatorTimed (x a b : Bits) (j : Nat) (r : Bank)
    (l : j ≤ leading x) (h : a.length ≤ lengthFor x j) :
    Route generator (sliced 0 x a b j ([]::[]::[]::r)) (queryClock.bound x.length)
      (sliced generator.length x (assembled x a (j+1)) b j ([]::[]::[]::r)) :=
  (generatorRun x a b j r h).weaken (queryBounds l h).right
#print axioms queryParts
#print axioms queryBounds
#print axioms generatorTimed
end SatReview.Gen.Hist.VM.Aff
