import SliceCount
namespace SatReview.Gen.Hist.VM
open Names
theorem emptySlice (x y : Bits) (d : Nat) (r : Bank) :
    Route sliceBlock ⟨11,x::[]::[]::tally d::y::r⟩ (3*d+1)
      ⟨15,x::[]::[]::[]::y::r⟩ := by
  have h : At sliceBlock 11 (.take 3 15 12 12) := rfl
  induction d with
  | zero => exact pull3 h x [] [] [] _
  | succ d ih =>
    rw [Nat.mul_succ,Nat.add_comm (3*d),Nat.add_assoc]
    have a := pull3 h x [] [] (tally (d+1)) (y::r)
    have u := take2 (show At sliceBlock 12 (.take 2 11 13 14) from rfl) x [] [] (tally d::y::r)
    exact ((a.join u).join ih).weaken (Nat.add_le_add_right (by decide) _)

theorem sliceRead (x b y : Bits) (d : Nat) (r : Bank) :
    Route sliceBlock ⟨11,x::[]::b::tally d::y::r⟩ (3*d+1)
      ⟨15,x::[]::b.drop d::[]::rev (b.take d) y::r⟩ := by
  have h : At sliceBlock 11 (.take 3 15 12 12) := rfl
  induction d generalizing b y with
  | zero => exact pull3 h x [] b [] _
  | succ d ih =>
    cases b with
    | nil => exact emptySlice x y (d+1) r
    | cons v b =>
      rw [Nat.mul_succ,Nat.add_comm (3*d),Nat.add_assoc]
      have a := pull3 h x [] (v::b) (tally (d+1)) (y::r)
      have u := take2 (show At sliceBlock 12 (.take 2 11 13 14) from rfl) x [] (v::b) (tally d::y::r)
      cases v with
      | false =>
        have e := Route.one (Step.put [x,[],b,tally d] y r (show At sliceBlock 13 (.put 4 false 11) from rfl))
        exact ((a.join u).join e).join (ih b _)
      | true =>
        have e := Route.one (Step.put [x,[],b,tally d] y r (show At sliceBlock 14 (.put 4 true 11) from rfl))
        exact ((a.join u).join e).join (ih b _)

theorem sliceReturn (x b y z : Bits) (r : Bank) :
    Route sliceBlock ⟨15,x::z::b::[]::y::r⟩ (2*y.length+1)
      ⟨18,x::rev y z::b::[]::[]::r⟩ := by
  have h : At sliceBlock 15 (.take 4 18 16 17) := rfl
  induction y generalizing z with
  | nil => exact Route.one (Step.take [x,z,b,[]] [] r h)
  | cons v y ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*y.length),Nat.add_assoc]
    have a := Route.one (Step.take [x,z,b,[]] (v::y) r h)
    cases v with
    | false => exact (a.join (put1 (show At sliceBlock 16 (.put 1 false 15) from rfl) x z _)).join (ih _)
    | true => exact (a.join (put1 (show At sliceBlock 17 (.put 1 true 15) from rfl) x z _)).join (ih _)
#print axioms emptySlice
#print axioms sliceRead
#print axioms sliceReturn
end SatReview.Gen.Hist.VM
