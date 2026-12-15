import AffineArity
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
-- Strip just the declaration on the copy. Register 7 backs up the entire source.
def copySource : Listing :=
  [.take 0 8 2 1, .put 7 true 0, .put 7 false 3, .take 0 8 4 5,
   .put 7 false 6, .put 7 true 7, .put 4 false 3, .put 4 true 3,
   .take 7 11 9 10, .put 0 false 8, .put 0 true 8]

variable (x b k y z u v : Bits) (r : Bank)

theorem sendBody :
    Route copySource ⟨3,x::[]::b::k::y::u::v::z::r⟩ (3*x.length+1)
      ⟨8,[]::[]::b::k::rev x y::u::v::rev x z::r⟩ := by
  have l : At copySource 3 (.take 0 8 4 5) := rfl
  induction x generalizing y z with
  | nil => exact take0 l [] _
  | cons d x ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (3*x.length),Nat.add_assoc]
    have a := take0 l (d::x) ([]::b::k::y::u::v::z::r)
    cases d with
    | false =>
      have t := push7 (show At copySource 4 (.put 7 false 6) from rfl) x [] b k y u v z r
      exact ((a.join t).join (push4 (show At copySource 6 (.put 4 false 3) from rfl)
        x [] b k y _)).join (ih _ _)
    | true =>
      have t := push7 (show At copySource 5 (.put 7 true 7) from rfl) x [] b k y u v z r
      exact ((a.join t).join (push4 (show At copySource 7 (.put 4 true 3) from rfl)
        x [] b k y _)).join (ih _ _)

theorem stripCopy :
    Route copySource ⟨0,x::[]::b::k::y::u::v::z::r⟩ (3*x.length+1)
      ⟨8,[]::[]::b::k::rev (tailBody x) y::u::v::rev x z::r⟩ := by
  have l : At copySource 0 (.take 0 8 2 1) := rfl
  induction x generalizing z with
  | nil => exact take0 l [] _
  | cons d x ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (3*x.length),Nat.add_assoc]
    have a := take0 l (d::x) ([]::b::k::y::u::v::z::r)
    cases d with
    | false =>
      have t := push7 (show At copySource 2 (.put 7 false 3) from rfl) x [] b k y u v z r
      exact ((a.join t).join (sendBody x b k y (false::z) u v r)).weaken
        (Nat.add_le_add_right (by decide) _)
    | true =>
      have t := push7 (show At copySource 1 (.put 7 true 0) from rfl) x [] b k y u v z r
      exact ((a.join t).join (ih _)).weaken (Nat.add_le_add_right (by decide) _)

theorem restoreSource :
    Route copySource ⟨8,z::[]::b::k::y::u::v::x::r⟩ (2*x.length+1)
      ⟨11,rev x z::[]::b::k::y::u::v::[]::r⟩ := by
  have l : At copySource 8 (.take 7 11 9 10) := rfl
  induction x generalizing z with
  | nil => exact pull7 l z [] b k y u v [] r
  | cons d x ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*x.length),Nat.add_assoc]
    have a := pull7 l z [] b k y u v (d::x) r
    cases d with
    | false => exact (a.join (put0 (show At copySource 9 (.put 0 false 8) from rfl) z _)).join (ih _)
    | true => exact (a.join (put0 (show At copySource 10 (.put 0 true 8) from rfl) z _)).join (ih _)
#print axioms sendBody
#print axioms stripCopy
#print axioms restoreSource
end SatReview.Gen.Hist.VM.Aff
