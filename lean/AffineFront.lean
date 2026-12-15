import AffineReader
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
def prependMarks : Nat → Bits → Bits
  | 0,x => x
  | n+1,x => prependMarks n (true::x)

theorem restoreFrame (x y b : Bits) (r : Bank) :
    Route readCode ⟨6,x::y::b::r⟩ (2*y.length+1) ⟨9,x::[]::rev y b::r⟩ := by
  have l : At readCode 6 (.take 1 9 7 8) := rfl
  induction y generalizing b with
  | nil => exact take1 l x [] _
  | cons v y ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*y.length),Nat.add_assoc]
    have t := take1 l x (v::y) (b::r)
    cases v with
    | false => exact (t.join (put2 (show At readCode 7 (.put 2 false 6) from rfl) x y b r)).join (ih _)
    | true => exact (t.join (put2 (show At readCode 8 (.put 2 true 6) from rfl) x y b r)).join (ih _)

theorem restoreMarks (x b : Bits) (j k : Nat) (r : Bank) :
    Route readCode ⟨9,x::tally k::b::tally j::r⟩ (3*j+1)
      ⟨12,prependMarks j x::tally (j+k)::b::[]::r⟩ := by
  have l : At readCode 9 (.take 3 12 10 10) := rfl
  induction j generalizing x k with
  | zero => rw [Nat.zero_add k]; exact pull3 l x _ b [] _
  | succ j ih =>
    rw [Nat.mul_succ,Nat.add_comm (3*j),Nat.add_assoc,Nat.succ_add j k]
    have t := pull3 l x (tally k) b (tally (j+1)) r
    have u := t.join (put0 (show At readCode 10 (.put 0 true 11) from rfl) x _)
    exact (u.join (put1 (show At readCode 11 (.put 1 false 9) from rfl) _ _ _)).join
      (ih _ (k+1))

theorem restoreLevel (x b : Bits) (j k : Nat) (r : Bank) :
    Route readCode ⟨12,x::tally j::b::tally k::r⟩ (2*j+1)
      ⟨14,x::[]::b::tally (j+k)::r⟩ := by
  have l : At readCode 12 (.take 1 14 13 13) := rfl
  induction j generalizing k with
  | zero => rw [Nat.zero_add k]; exact take1 l x [] _
  | succ j ih =>
    rw [Nat.mul_succ,Nat.add_comm (2*j),Nat.add_assoc,Nat.succ_add j k]
    have t := take1 l x (tally (j+1)) (b::tally k::r)
    exact (t.join (push3 (show At readCode 13 (.put 3 false 12) from rfl) _ _ _ _ _)).join
      (ih (k+1))
#print axioms restoreFrame
#print axioms restoreMarks
#print axioms restoreLevel
end SatReview.Gen.Hist.VM.Aff
