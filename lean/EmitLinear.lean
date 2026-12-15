import EmitTwoPass
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
theorem outputSum (n : Nat) : outputCost n = 40*n+10 := by
  unfold outputCost readCost
  rw [Nat.add_comm 1 (22*n+1),Nat.add_comm 1 (22*n+1+1),Nat.add_comm 5,
    Nat.add_assoc (18*n) 1,Nat.add_assoc (18*n),Nat.add_assoc (22*n) 1,
    Nat.add_assoc (22*n),Nat.add_assoc (22*n),Nat.add_left_comm 3,← Nat.add_assoc (22*n)]
  have z : 22*n+18*n = 40*n := (Rank.addProduct 22 18 n).symm
  rw [z]

theorem outputLower (xs : Signals) (g : Bits) :
    spareWeight xs + (g.length+1) ≤ (outputBits xs g).length := by
  induction xs with
  | nil => rw [spareWeight,Nat.zero_add]; exact Nat.le_refl _
  | cons x xs ih =>
    rw [spareWeight,Nat.add_assoc,outputLen]
    have h := Nat.mul_le_mul_right (outKey x).length (show 1 ≤ 2 by decide)
    rw [Nat.one_mul] at h
    exact Nat.le_trans (Nat.add_le_add (Nat.succ_le_succ h) ih) (Nat.le_succ _)

def total (gs : Gates) (xs : Signals) :=
  outputCost (spareWeight xs) + (2331*weights gs+1)
theorem charge (gs : Gates) (xs : Signals) :
    total gs xs ≤ 2331*(encode gs xs).length := by
  have h := outputLower xs (tape gs [false])
  rw [tapeWeight,List.length_cons,List.length_nil,Nat.add_assoc (weights gs)] at h
  apply Nat.le_trans _ (Nat.mul_le_mul_left 2331 h)
  rw [total,outputSum,Nat.mul_add,Nat.mul_add,Nat.add_assoc (40*_),
    Nat.add_left_comm 10,← Nat.add_assoc (40*_),← Nat.add_assoc (2331*_)]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (by decide : 40 ≤ 2331))
    (Nat.le_refl _)) (by decide : 10+1 ≤ 2331*2)
#print axioms outputSum
#print axioms outputLower
#print axioms charge
end SatReview.Gen.Hist.VM.Emit
