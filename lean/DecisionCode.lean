import ReverseTargets
namespace SatReview.Gen.Hist.VM.Decision
open Names Iso Aff
def ports : Ports := ⟨13,fun v => if v then 14 else 13⟩
def machine (ops : Code) :=
  let first := pointer ops 18 13 0
  changeOrder ++ ([Ins.take 3 first 13 13,Ins.put 3 false 15,Ins.put 3 true 15,
    Ins.take 1 16 15 15,
    Ins.take 2 17 16 16,Ins.take 0 (18+2*ops.length) 17 17] ++ interpreter ops 18 ports)

theorem executeLen (ops : Code) : (machine ops).length = 18+2*ops.length := by
  unfold machine
  dsimp only
  rw [lenCat,lenCat,interpreter,interpSize]
  rw [← Nat.add_assoc]
  rfl

variable (ops : Code)
theorem clean15 (x t : Bits) (r : Bank) :
    Route (machine ops) ⟨15,x::t::r⟩ (t.length+1)
      ⟨16,x::[]::r⟩ := by
  have a : At (machine ops) 15 (.take 1 16 15 15) := rfl
  induction t with
  | nil => exact take1 a x [] r
  | cons b t ih =>
    rw [List.length_cons,Nat.add_comm (Nat.succ t.length) 1]
    cases b with
    | false => exact (take1 a x (false::t) r).join ih
    | true => exact (take1 a x (true::t) r).join ih

theorem clean16 (x y t : Bits) (r : Bank) :
    Route (machine ops) ⟨16,x::y::t::r⟩ (t.length+1)
      ⟨17,x::y::[]::r⟩ := by
  have a : At (machine ops) 16 (.take 2 17 16 16) := rfl
  induction t with
  | nil => exact take2 a x y [] r
  | cons b t ih =>
    rw [List.length_cons,Nat.add_comm (Nat.succ t.length) 1]
    cases b with
    | false => exact (take2 a x y (false::t) r).join ih
    | true => exact (take2 a x y (true::t) r).join ih

theorem clean17 (t : Bits) (r : Bank) :
    Route (machine ops) ⟨17,t::r⟩ (t.length+1)
      ⟨(18+2*ops.length),[]::r⟩ := by
  have a : At (machine ops) 17 (.take 0 (18+2*ops.length) 17 17) := rfl
  induction t with
  | nil => exact take0 a  [] r
  | cons b t ih =>
    rw [List.length_cons,Nat.add_comm (Nat.succ t.length) 1]
    cases b with
    | false => exact (take0 a  (false::t) r).join ih
    | true => exact (take0 a  (true::t) r).join ih
theorem portValues : ports.fault = 13 ∧ ports.exit false = 13 ∧ ports.exit true = 14 :=
  ⟨rfl,rfl,rfl⟩
#print axioms executeLen
#print axioms clean15
#print axioms clean16
#print axioms clean17
#print axioms portValues
end SatReview.Gen.Hist.VM.Decision
