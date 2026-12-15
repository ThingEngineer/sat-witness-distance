import MultiBudget
namespace SatReview.Gen.Hist
open Names
variable {p : Chance} {base : Input} {x : HistoryState} {D : Nat}

structure VotingScale (p : Chance) (base : Input) (D : Nat) : Prop where
  word : base.w ≤ D
  bits : base.r ≤ D
  clauses : base.source.length ≤ D
  period : 2^base.r ≤ D
  stages : stageCap p base ≤ D
  tables : pairBudget base.axes ≤ D
  outputs : outputCount base.axes ≤ D

def votingScale (p : Chance) (b : Input) :=
  b.w + (b.r + (b.source.length + (2^b.r + (stageCap p b +
    (pairBudget b.axes + outputCount b.axes)))))

theorem fitsScale (p : Chance) (b : Input) : VotingScale p b (votingScale p b) := by
  have h {x y z : Nat} (t : x ≤ z) : x ≤ y+z := Nat.le_trans t (Nat.le_add_left _ _)
  exact ⟨Nat.le_add_right _ _,h (Nat.le_add_right _ _),h (h (Nat.le_add_right _ _)),
    h (h (h (Nat.le_add_right _ _))),h (h (h (h (Nat.le_add_right _ _)))),
    h (h (h (h (h (Nat.le_add_right _ _))))),h (h (h (h (h (Nat.le_add_left _ _)))))⟩

theorem mapsFit (a : shrinking p base x) : x.fst.length < stageCap p base :=
  callCap (Nat.lt_of_lt_of_le (scalePos p) (Nat.le_add_right _ _)) base.n a (twoInitial base)

theorem scaleVote (s : VotingScale p base D) (a : shrinking p base x) :
    PolyAt D 2396 14 (owners (atStage base x)).length := by
  have l := Nat.lt_of_lt_of_le (powPos _) s.period
  have two {i k : Nat} (u : i ≤ D) (e : 1 ≤ k) : PolyAt D 2 k i := by
    have z := atDegree l (atUnit u) e
    exact Nat.le_trans z (Nat.mul_le_mul_right _ (by decide : 1 ≤ 2))
  have f := frontScale (q := atStage base x) (L := 0) l s.word s.bits s.clauses
    (two s.period (by decide))
    (two (Nat.le_trans (Nat.le_of_lt (mapsFit a)) s.stages) (by decide))
  have up {i : Nat} (u : i ≤ D) : PolyAt D 1 14 i := atDegree l (atUnit u) (by decide)
  have r := atPlus (atFactor 5 (up (Nat.le_trans (Nat.sub_le _ 1) s.bits))) (up s.tables)
  have w := atPlus (atPlus (atFactor 6 (atPlus f r)) (up s.outputs)) (atConst l 1 14)
  exact atLess w (multiPositions _)

def packetFactor := (2396+1) + ((2396+3)*3+2)*(3*2396) + 2

theorem votePacket (s : VotingScale p base D) (a : shrinking p base x) :
    PolyAt D packetFactor 28 ((restrictedPacket (atStage base x)).length+1) := by
  have l := Nat.lt_of_lt_of_le (powPos _) s.period
  have z := scaleVote s a
  have e := atDegree l (atPlus z (atConst l 1 14)) (by decide : 14 ≤ 28)
  have b := atPlus z (atConst l 3 14)
  have c := atPlus (atTimes b (atConst l 3 0)) (atConst l 2 14)
  have r := atLess (atFactor 3 z) (classCount _)
  have k := atPlus (atTimes c r) (atConst l 1 28)
  have t := atPlus (atLess (atPlus e k) (cnfMaximum _ (classWidth _ (restrictedQuery _))))
    (atConst l 1 28)
  exact t
#print axioms fitsScale
#print axioms mapsFit
#print axioms scaleVote
#print axioms votePacket
end SatReview.Gen.Hist
