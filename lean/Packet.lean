import EncodingBudget
namespace SatReview.Gen.Hist
open Names
variable {D k : Nat} {d : Input}
def packet (d : Input) := putCNF (formula d) []

theorem packetBound (p : 0 < D) (z : (owners d).length ≤ D^k) :
    PolyAt D 46 (k+k) ((packet d).length+1) := by
  have a := atLess (atPower D k) z
  have b := atPlus a (atConst p 3 k)
  have c := atPlus (atTimes b (atConst p 3 0)) (atConst p 2 k)
  have l := atLess (atFactor 3 a) (countClauses d)
  have m := atPlus (atTimes c l) (atConst p 1 (k+k))
  have e := atDegree p (atPlus a (atConst p 1 k)) (Nat.le_add_right k k)
  exact atPlus (atLess (atPlus e m) (cnfMaximum _ (compiledWidth d))) (atConst p 1 (k+k))

theorem powersAt {x C : Nat} (h : PolyAt D C k x) (m : Nat) :
    PolyAt D (C^m) (k*m) (x^m) := by
  induction m with
  | zero =>
    unfold PolyAt
    rw [Nat.mul_zero,Nat.pow_zero,Nat.pow_zero,Nat.pow_zero]
    exact Nat.le_refl _
  | succ m ih =>
    rw [Nat.pow_succ,Nat.mul_succ,Nat.pow_succ]
    exact atTimes ih h

def oracleCharge (m : Program) (d : Input) :=
  ((packet d).length+1) + fuel m (packet d) + (owners d).length

def feeFactor (m : Program) := 46 + m.clock.factor*46^m.clock.power + 1
def feePower (m : Program) (k : Nat) := (k+k)+(k+k)*m.clock.power

theorem feeBound (m : Program) (p : 0 < D) (z : (owners d).length ≤ D^k) :
    PolyAt D (feeFactor m) (feePower m k) (oracleCharge m d) := by
  have u := packetBound p z
  have f := atFactor m.clock.factor (powersAt u m.clock.power)
  have l := Nat.le_add_right (k+k) ((k+k)*m.clock.power)
  exact atPlus (atPlus (atDegree p u l) (atDegree p f (Nat.le_add_left _ _)))
    (atDegree p (atLess (atPower D k) z) (Nat.le_trans (Nat.le_add_right _ _) l))
#print axioms packetBound
#print axioms powersAt
#print axioms feeBound
end SatReview.Gen.Hist
