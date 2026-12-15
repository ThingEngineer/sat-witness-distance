import EmitUse
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
theorem plusFactor {m i j a b : Nat} (l : a ≤ i*m) (r : b ≤ j*m) :
    a+b ≤ (i+j)*m := by
  rw [Rank.addProduct]
  exact Nat.add_le_add l r

theorem oneFactor {a m : Nat} (h : a ≤ m) : a ≤ 1*m := by rw [Nat.one_mul]; exact h
theorem gateRatio (g : Gate) : gateWeight g ≤ 18*massRows (rows g) := by
  let m := massRows (rows g)
  have h := uses g
  have l : 1 ≤ m := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) h.a
  have k (i : Nat) : i ≤ i*m := Nat.le_trans (Nat.le_of_eq (Nat.mul_one i).symm)
    (Nat.mul_le_mul_left i l)
  have e := Nat.le_trans (gateRange g []).right (k 9)
  rw [gateWeight,recordBits,fieldLen]
  exact plusFactor (plusFactor (oneFactor h.a) (plusFactor (oneFactor h.b)
    (plusFactor (oneFactor h.c) (plusFactor (oneFactor h.z)
      (plusFactor e (k 4)))))) (k 1)

theorem ratio (gs : Gates) : weights gs ≤ 18*massRows (expand gs) := by
  induction gs with
  | nil => exact Nat.zero_le _
  | cons g gs ih =>
    rw [weights,expand,massJoin,Nat.mul_add,Nat.add_comm (weights gs)]
    exact Nat.add_le_add (gateRatio g) ih
#print axioms plusFactor
#print axioms oneFactor
#print axioms gateRatio
#print axioms ratio
end SatReview.Gen.Hist.VM.Emit
