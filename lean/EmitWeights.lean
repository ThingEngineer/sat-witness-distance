import EmitVariable
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
theorem extraTag (a : Gate) (g : Bits) :
    (gateBits a g).length = g.length + (gateBits a []).length := by cases a <;> rfl

def gateWeight (a : Gate) := (recordBits a []).length+1
def weights : Gates → Nat
  | [] => 0
  | a::as => weights as + gateWeight a

theorem fieldShift (v : Args) (g : Bits) (t : Nat) (u : Bits)
    (h : g.length = t+u.length) : (fields v g).length = t+(fields v u).length := by
  rw [fieldLen,fieldLen,h,Nat.add_assoc t,
    Nat.add_left_comm (fieldCost v.z) t,Nat.add_left_comm (fieldCost v.c) t,
    Nat.add_left_comm (fieldCost v.b) t,Nat.add_left_comm (fieldCost v.a) t]

theorem recordShift (a : Gate) (g : Bits) :
    (true::recordBits a g).length = gateWeight a + g.length := by
  rw [gateWeight,List.length_cons,recordBits,recordBits,
    fieldShift _ _ g.length _ (extraTag a g),Nat.add_comm _ g.length]
  rfl

theorem tapeWeight (xs : Gates) (g : Bits) : (tape xs g).length = weights xs + g.length := by
  induction xs generalizing g with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => rw [tape,ih,recordShift,weights,Nat.add_assoc]

def spareWeight : Signals → Nat
  | [] => 0
  | x::xs => (outKey x).length+1 + spareWeight xs

theorem spareLower (xs : Signals) (g : Bits) : spareWeight xs ≤ (outputBits xs g).length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [spareWeight,outputLen]
    have h := Nat.mul_le_mul_right (outKey x).length (show 1 ≤ 2 by decide)
    rw [Nat.one_mul] at h
    exact Nat.le_trans (Nat.add_le_add (Nat.succ_le_succ h) ih) (Nat.le_succ _)
#print axioms extraTag
#print axioms fieldShift
#print axioms recordShift
#print axioms tapeWeight
#print axioms spareLower
end SatReview.Gen.Hist.VM.Emit
