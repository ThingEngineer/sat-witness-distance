import MomentAddition
namespace SatReview.Gen.Hist.Walsh
open Names
variable {X : SignTable} {n d i : Nat}

def columnTerm (X : SignTable) (w : Nat → Z) (i t : Nat) := w i*col X i t

theorem formStep (X : SignTable) (w : Nat → Z) (i t : Nat) :
    form X w (i+1) t = form X w i t + columnTerm X w i t := rfl

theorem termEnergy (X : SignTable) (w : Nat → Z) (i t : Nat) :
    energyZ (columnTerm X w i t) = energyZ (w i) := by
  apply numInj
  rw [← sqVal,columnTerm,sqMul,col,signSq,mo,sqVal]

theorem termMoments (X : SignTable) (w : Nat → Z) (i n : Nat) :
    second n (columnTerm X w i) = n*energyZ (w i) ∧
    fourth n (columnTerm X w i) = n*square (energyZ (w i)) ∧
    jointEnergy n (columnTerm X w i) (form X w i) = energyZ (w i)*second n (form X w i) :=
  ⟨(sumCongr _ _ n (fun t _ => termEnergy X w i t)).trans (addConst _ _),
    (sumCongr _ _ n (fun t _ => congrArg square (termEnergy X w i t))).trans (addConst _ _),
    (sumCongr _ _ n (fun t _ => congrArg (fun a => a*energyZ (form X w i t))
      (termEnergy X w i t))).trans (scaleSum _ _ _)⟩

theorem termNeutral (a : fourWise n d X) (l : i < d) (w : Nat → Z) :
    neutral X n i 3 (columnTerm X w i) ∧
    neutral X n i 3 (fun t => cube (columnTerm X w i t)) := by
  have h := constantTimes (columnNeutral a l) (w i)
  refine ⟨h,?_⟩
  intro ps r e
  have u (t : Nat) : cube (columnTerm X w i t) = sq (w i)*columnTerm X w i t := by
    rw [cube,sqVal,termEnergy,← sqVal]
  exact (totalCong _ _ n (fun t _ => congrArg (fun x => x*num (mask X t ps)) (u t))).trans
    (constantTimes h (sq (w i)) ps r e)

theorem momentStep (a : fourWise n d X) (l : i < d) (w : Nat → Z) :
    let f := form X w i
    let g := columnTerm X w i
    second n (form X w (i+1)) = second n g + second n f ∧
    fourth n (form X w (i+1)) = fourth n g + fourth n f + 6*jointEnergy n g f := by
  intro f g
  have b := termNeutral a l w
  have p := appendForm b.left w (Nat.le_refl i)
  have t := appendForm (appendForm p w (Nat.le_refl i)) w (Nat.le_refl i)
  have e (r : Nat) : g r * cube (f r) = ((g r*f r)*f r)*f r := by
    rw [cube,sq,ma,ma,ma]
  have h := (totalCong _ _ n (fun r _ => e r)).trans (meanZero t)
  have u := meanZero (appendForm b.right w (Nat.le_refl i))
  have v (t : Nat) : form X w (i+1) t = g t+f t := ac _ _
  have e₂ : second n (form X w (i+1)) = second n (fun t => g t+f t) :=
    sumCongr _ _ n (fun t _ => congrArg energyZ (v t))
  have e₄ : fourth n (form X w (i+1)) = fourth n (fun t => g t+f t) :=
    sumCongr _ _ n (fun t _ => congrArg fourthZ (v t))
  exact ⟨e₂.trans (secondPlus (f:=g) (g:=f) (meanZero p)),
    e₄.trans (fourthPlus (f:=g) (g:=f) u h)⟩
#print axioms formStep
#print axioms termEnergy
#print axioms termMoments
#print axioms termNeutral
#print axioms momentStep
end SatReview.Gen.Hist.Walsh
