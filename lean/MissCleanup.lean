import RetryMachine
namespace SatReview.Gen.Hist.VM
open Names
-- On total failure return the empty proposal. The verifier still runs.
def cleanup : Listing :=
  [.take 2 1 0 0, .take 0 4 2 3, .put 2 false 1, .put 2 true 1,
   .take 2 18 5 6, .put 1 false 4, .put 1 true 4]

theorem clearTape (x b : Bits) (r : Bank) :
    Route cleanup ⟨0,x::[]::b::r⟩ (b.length+1) ⟨1,x::[]::[]::r⟩ := by
  have a := take2 (show At cleanup 0 (.take 2 1 0 0) from rfl)
  induction b with
  | nil => exact a x [] [] r
  | cons v b ih =>
    rw [List.length_cons,Nat.add_comm (Nat.succ b.length) 1]
    cases v with
    | false => exact (a x [] (false::b) r).join ih
    | true => exact (a x [] (true::b) r).join ih

theorem sendOriginal (x y : Bits) (r : Bank) :
    Route cleanup ⟨1,x::[]::y::r⟩ (2*x.length+1) ⟨4,[]::[]::rev x y::r⟩ := by
  induction x generalizing y with
  | nil => exact take0 (show At cleanup 1 (.take 0 4 2 3) from rfl) [] _
  | cons v x ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*x.length),Nat.add_assoc]
    have a := take0 (show At cleanup 1 (.take 0 4 2 3) from rfl) (v::x) ([]::y::r)
    cases v with
    | false => exact (a.join (put2 (show At cleanup 2 (.put 2 false 1) from rfl) x [] y r)).join (ih _)
    | true => exact (a.join (put2 (show At cleanup 3 (.put 2 true 1) from rfl) x [] y r)).join (ih _)

theorem returnOriginal (x y : Bits) (r : Bank) :
    Route cleanup ⟨4,[]::y::x::r⟩ (2*x.length+1) ⟨18,[]::rev x y::[]::r⟩ := by
  induction x generalizing y with
  | nil => exact take2 (show At cleanup 4 (.take 2 18 5 6) from rfl) [] y [] r
  | cons v x ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*x.length),Nat.add_assoc]
    have a := take2 (show At cleanup 4 (.take 2 18 5 6) from rfl) [] y (v::x) r
    cases v with
    | false => exact (a.join (put1 (show At cleanup 5 (.put 1 false 4) from rfl) [] y _)).join (ih _)
    | true => exact (a.join (put1 (show At cleanup 6 (.put 1 true 4) from rfl) [] y _)).join (ih _)
#print axioms clearTape
#print axioms sendOriginal
#print axioms returnOriginal
end SatReview.Gen.Hist.VM
