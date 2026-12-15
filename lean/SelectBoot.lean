import SelectAnswers
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
-- Standalone adapter. Copy the packet from register 0 into register 1.
def arrange : Listing :=
  [.take 0 3 1 2, .put 2 false 0, .put 2 true 0,
   .take 2 6 4 5, .put 1 false 3, .put 1 true 3]

theorem send (x z : Bits) (r : Bank) :
    Route arrange ⟨0,x::[]::z::r⟩ (2*x.length+1) ⟨3,[]::[]::rev x z::r⟩ := by
  have l : At arrange 0 (.take 0 3 1 2) := rfl
  induction x generalizing z with
  | nil => exact take0 l [] _
  | cons v x ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*x.length),Nat.add_assoc]
    have t := take0 l (v::x) ([]::z::r)
    cases v with
    | false => exact (t.join (put2 (show At arrange 1 (.put 2 false 0) from rfl) _ _ _ _)).join (ih _)
    | true => exact (t.join (put2 (show At arrange 2 (.put 2 true 0) from rfl) _ _ _ _)).join (ih _)

theorem receive (x z : Bits) (r : Bank) :
    Route arrange ⟨3,[]::z::x::r⟩ (2*x.length+1) ⟨6,[]::rev x z::[]::r⟩ := by
  have l : At arrange 3 (.take 2 6 4 5) := rfl
  induction x generalizing z with
  | nil => exact take2 l [] z [] _
  | cons v x ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*x.length),Nat.add_assoc]
    have t := take2 l [] z (v::x) r
    cases v with
    | false => exact (t.join (put1 (show At arrange 4 (.put 1 false 3) from rfl) _ _ _)).join (ih _)
    | true => exact (t.join (put1 (show At arrange 5 (.put 1 true 3) from rfl) _ _ _)).join (ih _)

def solo (y : Bits) : Head := ⟨[],y,[],[]⟩

theorem arrangeRun (y : Bits) :
    Runs arrange (y::zeros 10) (2*y.length+1+(2*y.length+1)) (start (solo y) []) := by
  have t := receive (rev y []) [] (zeros 8)
  rw [revLen,List.length_nil,Nat.add_zero,undo] at t
  exact (send y [] (zeros 8)).join t

def reportCode : Listing :=
  [.take 1 1 0 0, .take 4 2 2 3, .put 0 false 4, .put 0 true 4]

theorem drainInput (y : Bits) (r : Bank) :
    Route reportCode ⟨0,[]::y::r⟩ (y.length+1) ⟨1,[]::[]::r⟩ := by
  have l : At reportCode 0 (.take 1 1 0 0) := rfl
  induction y with
  | nil => exact take1 l [] [] _
  | cons v y ih =>
    rw [List.length_cons,Nat.add_comm (Nat.succ y.length)]
    have t := take1 l [] (v::y) r
    cases v <;> exact t.join ih

theorem reportRun (y : Bits) (v : Bool) :
    Runs reportCode (result (solo y) v []) (y.length+1+1+1) ([v]::zeros 10) := by
  have a := drainInput y ([]::[]::finalBit v::zeros 6)
  have b := pull4 (show At reportCode 1 (.take 4 2 2 3) from rfl) [] [] [] [] (finalBit v) (zeros 6)
  cases v with
  | false => exact (a.join b).join (put0 (show At reportCode 2 (.put 0 false 4) from rfl) _ _)
  | true => exact (a.join b).join (put0 (show At reportCode 3 (.put 0 true 4) from rfl) _ _)
#print axioms send
#print axioms receive
#print axioms arrangeRun
#print axioms drainInput
#print axioms reportRun
end SatReview.Gen.Hist.VM.Selector
