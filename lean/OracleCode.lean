import MachineInclusions
namespace SatReview.Gen.Hist.VM
open Names
-- A deterministic call returning the raw left stack even when stop is false.
-- The first three scratch slots are reset on both normal and fault exits.
def oraclePorts : Ports := ⟨13,fun _ => 14⟩
def executeBlock (ops : Code) :=
  let first := pointer ops 16 13 0
  changeOrder ++ ([Ins.take 3 first 13 13,Ins.take 1 14 13 13,
    Ins.take 2 15 14 14,Ins.take 0 (16+2*ops.length) 15 15] ++ interpreter ops 16 oraclePorts)

theorem executeLen (ops : Code) : (executeBlock ops).length = 16+2*ops.length := by
  unfold executeBlock
  dsimp only
  rw [lenCat,lenCat,interpreter,interpSize]
  rw [← Nat.add_assoc]
  rfl

variable (ops : Code)
theorem clean13 (x t : Bits) (r : Bank) :
    Route (executeBlock ops) ⟨13,x::t::r⟩ (t.length+1)
      ⟨14,x::[]::r⟩ := by
  have a : At (executeBlock ops) 13 (.take 1 14 13 13) := rfl
  induction t with
  | nil => exact take1 a x [] r
  | cons b t ih =>
    rw [List.length_cons,Nat.add_comm (Nat.succ t.length) 1]
    cases b with
    | false => exact (take1 a x (false::t) r).join ih
    | true => exact (take1 a x (true::t) r).join ih

theorem clean14 (x y t : Bits) (r : Bank) :
    Route (executeBlock ops) ⟨14,x::y::t::r⟩ (t.length+1)
      ⟨15,x::y::[]::r⟩ := by
  have a : At (executeBlock ops) 14 (.take 2 15 14 14) := rfl
  induction t with
  | nil => exact take2 a x y [] r
  | cons b t ih =>
    rw [List.length_cons,Nat.add_comm (Nat.succ t.length) 1]
    cases b with
    | false => exact (take2 a x y (false::t) r).join ih
    | true => exact (take2 a x y (true::t) r).join ih

theorem clean15 (t : Bits) (r : Bank) :
    Route (executeBlock ops) ⟨15,t::r⟩ (t.length+1)
      ⟨(16+2*ops.length),[]::r⟩ := by
  have a : At (executeBlock ops) 15 (.take 0 (16+2*ops.length) 15 15) := rfl
  induction t with
  | nil => exact take0 a  [] r
  | cons b t ih =>
    rw [List.length_cons,Nat.add_comm (Nat.succ t.length) 1]
    cases b with
    | false => exact (take0 a  (false::t) r).join ih
    | true => exact (take0 a  (true::t) r).join ih
#print axioms executeLen
#print axioms clean13
#print axioms clean14
#print axioms clean15
end SatReview.Gen.Hist.VM
