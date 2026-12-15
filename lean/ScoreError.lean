import Loss
namespace SatReview.Gen.Names
def reducedLoss (d : Input) (z : Word (owners d).length) (a : Env) :=
  sumFirst (fun i => slotLoss a (cutoff d) (extend _ z i) ((owners d).getD i R))
    (owners d).length

theorem reductionCost (d : Input) (z v : Word (owners d).length) (a : Env)
    (same : ∀ i, encoded d a i = v i) :
    Near (2*ham z v) (reducedLoss d z a)
      (count (owners d) + weigh (cutFee a (cutoff d)) (owners d)) := by
  let xs := owners d
  let f := fun i => 2*bit (xor2 (extend _ z i) (extend _ v i))
  let l := fun i => slotLoss a (cutoff d) (extend _ z i) (xs.getD i R)
  let r := fun x : Wire => bit x.plain
  let t := cutFee a (cutoff d)
  have h (i : Nat) (hi : i < xs.length) :
      Near (f i) (l i) (r (xs.getD i R) + t (xs.getD i R)) := by
    have e : extend _ v i = a (xs.getD i R).id := by
      unfold extend
      rw [dif_pos hi]
      exact (same ⟨i,hi⟩).symm
    have q := oneSlot a (cutoff d) (extend _ z i) (xs.getD i R)
    rw [← e] at q
    exact q
  have q := sumNear f l (fun i => r (xs.getD i R)) (fun i => t (xs.getD i R)) xs.length h
  have eq : sumFirst f xs.length = 2*ham z v := twiceDist _ _ _
  rw [eq,indexed xs r,indexed xs t] at q
  have er : weigh r xs = count xs := plainCount xs
  rw [er] at q
  exact q

-- Both directions are inequalities on naturals, without signed truncation.
theorem physicalError (d : Input) (z v : Word (owners d).length) (sat : Sat (formula d) v) :
    Near (2*ham z v) (reducedLoss d z (decode d v))
      (count (owners d) + deviation d.maps.length d.r) :=
  nearGrow (reductionCost d z v _ (roundTrip d v sat))
    (Nat.add_le_add_left (totalCharge d _ (decodeValid d v sat)) _)

theorem errorCeiling (d : Input) (z v : Word (owners d).length) (sat : Sat (formula d) v)
    (s : Nat) (hw : d.w ≤ s) (hm : d.source.length ≤ s) (hr : d.r ≤ s) :
    Near (2*ham z v) (reducedLoss d z (decode d v))
      (1260*((d.maps.length+1)*(s*(s*s)))) :=
  nearGrow (physicalError d z v sat) (budgetWithTreeAllowance d s hw hm hr)

theorem halfNecessary (d : Input) (z v : Word (owners d).length) (sat : Sat (formula d) v)
    (closeEnough : Half (owners d).length (ham z v)) :
    reducedLoss d z (decode d v) ≤
      (owners d).length + (count (owners d) + deviation d.maps.length d.r) := by
  have h : 2*ham z v ≤ (owners d).length := by
    rw [Nat.mul_comm,Nat.mul_succ,Nat.mul_one]
    exact closeEnough
  exact Nat.le_trans (physicalError d z v sat).right (Nat.add_le_add_right h _)
#print axioms reductionCost
#print axioms physicalError
#print axioms errorCeiling
#print axioms halfNecessary
end SatReview.Gen.Names
