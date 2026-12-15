import BatchAccount
namespace SatReview.Gen.Hist.VM
open Names
def changeOrder : Listing :=
  [.take 0 3 1 2, .put 3 false 0, .put 3 true 0,
   .take 3 6 4 5, .put 1 false 3, .put 1 true 3,
   .take 2 9 7 8, .put 3 false 6, .put 3 true 6,
   .take 3 12 10 11, .put 0 false 9, .put 0 true 9]

theorem pass0 (x b c y : Bits) (r : Bank) :
    Route changeOrder ⟨0,x::b::c::y::r⟩ (2*x.length+1) ⟨3,[]::b::c::rev x y::r⟩ := by
  have l : At changeOrder 0 (.take 0 3 1 2) := rfl
  induction x generalizing y with
  | nil => exact take0 l  [] _
  | cons v x ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*x.length),Nat.add_assoc]
    have u := take0 l (v::x) (b::c::y::r)
    cases v with
    | false => exact (u.join (push3 (show At changeOrder 1 (.put 3 false 0) from rfl) x b c y _)).join (ih _)
    | true => exact (u.join (push3 (show At changeOrder 2 (.put 3 true 0) from rfl) x b c y _)).join (ih _)

theorem pass3 (a y c x : Bits) (r : Bank) :
    Route changeOrder ⟨3,a::y::c::x::r⟩ (2*x.length+1) ⟨6,a::rev x y::c::[]::r⟩ := by
  have l : At changeOrder 3 (.take 3 6 4 5) := rfl
  induction x generalizing y with
  | nil => exact pull3 l a y c [] _
  | cons v x ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*x.length),Nat.add_assoc]
    have u := pull3 l a y c (v::x) (r)
    cases v with
    | false => exact (u.join (put1 (show At changeOrder 4 (.put 1 false 3) from rfl) a y _)).join (ih _)
    | true => exact (u.join (put1 (show At changeOrder 5 (.put 1 true 3) from rfl) a y _)).join (ih _)

theorem pass6 (a b x y : Bits) (r : Bank) :
    Route changeOrder ⟨6,a::b::x::y::r⟩ (2*x.length+1) ⟨9,a::b::[]::rev x y::r⟩ := by
  have l : At changeOrder 6 (.take 2 9 7 8) := rfl
  induction x generalizing y with
  | nil => exact take2 l a b [] _
  | cons v x ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*x.length),Nat.add_assoc]
    have u := take2 l a b (v::x) (y::r)
    cases v with
    | false => exact (u.join (push3 (show At changeOrder 7 (.put 3 false 6) from rfl) a b x y _)).join (ih _)
    | true => exact (u.join (push3 (show At changeOrder 8 (.put 3 true 6) from rfl) a b x y _)).join (ih _)

theorem pass9 (y b c x : Bits) (r : Bank) :
    Route changeOrder ⟨9,y::b::c::x::r⟩ (2*x.length+1) ⟨12,rev x y::b::c::[]::r⟩ := by
  have l : At changeOrder 9 (.take 3 12 10 11) := rfl
  induction x generalizing y with
  | nil => exact pull3 l y b c [] _
  | cons v x ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*x.length),Nat.add_assoc]
    have u := pull3 l y b c (v::x) (r)
    cases v with
    | false => exact (u.join (put0 (show At changeOrder 10 (.put 0 false 9) from rfl) y _)).join (ih _)
    | true => exact (u.join (put0 (show At changeOrder 11 (.put 0 true 9) from rfl) y _)).join (ih _)

def movingTime (x b : Nat) := 2*x+1+(2*x+1)+(2*b+1)+(2*b+1)
theorem reorder (x b : Bits) (r : Bank) :
    Route changeOrder ⟨0,x::[]::b::[]::r⟩ (movingTime x.length b.length)
      ⟨12,b::x::[]::[]::r⟩ := by
  have a := pass0 x [] b [] r
  have t := pass3 [] [] b (rev x []) r
  have u := pass6 [] x b [] r
  have v := pass9 [] x [] (rev b []) r
  rw [revLen,List.length_nil,Nat.add_zero,undo] at t v
  exact ((a.join t).join u).join v
#print axioms pass0
#print axioms pass3
#print axioms pass6
#print axioms pass9
#print axioms reorder
end SatReview.Gen.Hist.VM
