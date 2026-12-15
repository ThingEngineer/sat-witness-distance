import TMCallFinish
namespace SatReview.Gen.Hist.VM.TMCall
open Names Iso Aff Selector Schedule Query Forge TapeTM
def spare : TapeTM.Cells → Bits
  | [] => []
  | none::t => Emulate.bits t
  | some _::t => spare t

theorem extract (c : TapeTM.Table) (s : TapeTM.Cells) (y z w u : Bits) :
    Route (TMCall.emit c) ⟨21,buffer (Emulate.bits s) y z w u⟩ (3*(readout s).length+1)
      ⟨25,buffer (spare s) y z w (rev (readout s) u)⟩ := by
  have h : At (TMCall.emit c) 21 (.take 1 25 25 22) := rfl
  have g : At (TMCall.emit c) 22 (.take 1 25 23 24) := rfl
  induction s generalizing u with
  | nil => exact take1 h [] [] _
  | cons v s ih =>
    cases v with
    | none => exact take1 h [] (false::Emulate.bits s) _
    | some v =>
      rw [readout,List.length_cons,Nat.mul_succ,Nat.add_comm (3*(readout s).length),Nat.add_assoc]
      let b := Emulate.bits s
      have e := (take1 h [] (true::v::b) [y,z,w,u]).join (take1 g [] (v::b) _)
      cases v with
      | false =>
        exact (e.join (push5 (show At (TMCall.emit c) 23 (.put 5 false 21) from rfl)
          [] b y z w u [])).join (ih _)
      | true =>
        exact (e.join (push5 (show At (TMCall.emit c) 24 (.put 5 true 21) from rfl)
          [] b y z w u [])).join (ih _)

theorem fits (s : TapeTM.Cells) : (readout s).length ≤ (Emulate.bits s).length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons v s ih =>
    cases v with
    | none => exact Nat.zero_le _
    | some v => exact Nat.le_trans (Nat.succ_le_succ ih) (Nat.le_succ _)
#print axioms extract
#print axioms fits
end SatReview.Gen.Hist.VM.TMCall
