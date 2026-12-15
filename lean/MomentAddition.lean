import ConditionalZero
namespace SatReview.Gen.Hist.Walsh
open Names
def second (n : Nat) (f : Nat → Z) := sumFirst (fun t => energyZ (f t)) n
def fourth (n : Nat) (f : Nat → Z) := sumFirst (fun t => fourthZ (f t)) n
def jointEnergy (n : Nat) (f g : Nat → Z) :=
  sumFirst (fun t => energyZ (f t)*energyZ (g t)) n

theorem sumSq (f : Nat → Z) (n : Nat) :
    total (fun t => sq (f t)) n = num (second n f) :=
  (totalCong _ _ n (fun t _ => sqVal (f t))).trans (totalNum _ _)

theorem sumQuart (f : Nat → Z) (n : Nat) :
    total (fun t => quart (f t)) n = num (fourth n f) :=
  (totalCong _ _ n (fun t _ => quartVal (f t))).trans (totalNum _ _)

theorem sumJoint (f g : Nat → Z) (n : Nat) :
    total (fun t => sq (f t)*sq (g t)) n = num (jointEnergy n f g) := by
  have e (t : Nat) : sq (f t)*sq (g t) = num (energyZ (f t)*energyZ (g t)) := by
    rw [sqVal,sqVal,numMul]
  exact (totalCong _ _ n (fun t _ => e t)).trans (totalNum _ _)

variable {f g : Nat → Z} {n : Nat}

theorem secondPlus (h : total (fun t => f t*g t) n = num 0) :
    second n (fun t => f t+g t) = second n f + second n g := by
  apply numInj
  rw [← sumSq,← numAdd,← sumSq,← sumSq]
  have e := totalCong _ _ n (fun t _ => sqPlus (f t) (g t))
  rw [totalAdd,totalAdd,totalMul,h,mz,az] at e
  exact e

theorem fourthPlus (h : total (fun t => cube (f t)*g t) n = num 0)
    (l : total (fun t => f t*cube (g t)) n = num 0) :
    fourth n (fun t => f t+g t) = fourth n f + fourth n g + 6*jointEnergy n f g := by
  apply numInj
  rw [← sumQuart,← numAdd,← numAdd,← numMul,← sumQuart,← sumQuart,← sumJoint]
  have e := totalCong _ _ n (fun t _ => quartPlus (f t) (g t))
  rw [totalAdd,totalAdd,totalAdd,totalMul,totalMul,totalAdd,h,l,az,mz,az] at e
  exact e

theorem energyMul (a b : Z) : energyZ (a*b) = energyZ a * energyZ b := by
  apply numInj
  rw [← sqVal,sqMul,sqVal,sqVal,numMul]

theorem energyNeg (a : Z) : energyZ (-a) = energyZ a := by
  apply numInj
  rw [← sqVal,sqNeg,sqVal]
#print axioms sumSq
#print axioms sumQuart
#print axioms sumJoint
#print axioms secondPlus
#print axioms fourthPlus
#print axioms energyMul
#print axioms energyNeg
end SatReview.Gen.Hist.Walsh
