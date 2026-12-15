import AffineInput
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
def outCode : Listing :=
  [.take 0 1 0 0, .take 2 2 1 1, .take 3 3 2 2,
   .take 1 6 4 5, .put 2 false 3, .put 2 true 3,
   .take 2 9 7 8, .put 0 false 6, .put 0 true 6]

theorem clearInput (x : Bits) (r : Bank) :
    Route outCode ⟨0,x::r⟩ (x.length+1) ⟨1,[]::r⟩ := by
  have a : At outCode 0 (.take 0 1 0 0) := rfl
  induction x with
  | nil => exact take0 a [] _
  | cons d x ih =>
    rw [List.length_cons,Nat.add_comm (Nat.succ x.length)]
    cases d <;> exact (take0 a _ _).join ih

theorem clearUnused (y b : Bits) (r : Bank) :
    Route outCode ⟨1,[]::y::b::r⟩ (b.length+1) ⟨2,[]::y::[]::r⟩ := by
  have a : At outCode 1 (.take 2 2 1 1) := rfl
  induction b with
  | nil => exact take2 a [] y [] _
  | cons d b ih =>
    rw [List.length_cons,Nat.add_comm (Nat.succ b.length)]
    cases d <;> exact (take2 a [] y _ _).join ih

theorem clearLevel (y : Bits) (j : Nat) (r : Bank) :
    Route outCode ⟨2,[]::y::[]::tally j::r⟩ (j+1) ⟨3,[]::y::[]::[]::r⟩ := by
  have l : At outCode 2 (.take 3 3 2 2) := rfl
  induction j with
  | zero => exact pull3 l [] y [] [] _
  | succ j ih =>
    rw [Nat.add_comm (Nat.succ j)]
    exact (pull3 l [] y [] (tally (j+1)) r).join ih

theorem outSave (y w : Bits) (r : Bank) :
    Route outCode ⟨3,[]::y::w::r⟩ (2*y.length+1) ⟨6,[]::[]::rev y w::r⟩ := by
  have l : At outCode 3 (.take 1 6 4 5) := rfl
  induction y generalizing w with
  | nil => exact take1 l [] [] _
  | cons d y ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*y.length),Nat.add_assoc]
    have a := take1 l [] (d::y) (w::r)
    cases d with
    | false => exact (a.join (put2 (show At outCode 4 (.put 2 false 3) from rfl) _ _ _ _)).join (ih _)
    | true => exact (a.join (put2 (show At outCode 5 (.put 2 true 3) from rfl) _ _ _ _)).join (ih _)

theorem outRestore (y w : Bits) (r : Bank) :
    Route outCode ⟨6,w::[]::y::r⟩ (2*y.length+1) ⟨9,rev y w::[]::[]::r⟩ := by
  have l : At outCode 6 (.take 2 9 7 8) := rfl
  induction y generalizing w with
  | nil => exact take2 l w [] [] _
  | cons d y ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*y.length),Nat.add_assoc]
    have a := take2 l w [] (d::y) r
    cases d with
    | false => exact (a.join (put0 (show At outCode 7 (.put 0 false 6) from rfl) _ _)).join (ih _)
    | true => exact (a.join (put0 (show At outCode 8 (.put 0 true 6) from rfl) _ _)).join (ih _)
#print axioms clearInput
#print axioms clearUnused
#print axioms clearLevel
#print axioms outSave
#print axioms outRestore
end SatReview.Gen.Hist.VM.Aff
