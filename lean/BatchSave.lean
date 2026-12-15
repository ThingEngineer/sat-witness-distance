import TransientSpace
namespace SatReview.Gen.Hist.VM
open Names
variable (ops : Code)

theorem clear19 (x y : Bits) (r : Bank) :
    Route (batchCode ops) ⟨19,x::y::r⟩ (y.length+1)
      ⟨20,x::[]::r⟩ := by
  induction y with
  | nil => exact take1 (bpc19 ops) x [] r
  | cons b s ih =>
    rw [List.length_cons,Nat.add_comm (Nat.succ s.length) 1]
    cases b with
    | false => exact (take1 (bpc19 ops) x (false::s) r).join ih
    | true => exact (take1 (bpc19 ops) x (true::s) r).join ih

theorem clear25 (x y z : Bits) (r : Bank) :
    Route (batchCode ops) ⟨25,x::y::z::r⟩ (z.length+1)
      ⟨26,x::y::[]::r⟩ := by
  induction z with
  | nil => exact take2 (bpc25 ops) x y [] r
  | cons b s ih =>
    rw [List.length_cons,Nat.add_comm (Nat.succ s.length) 1]
    cases b with
    | false => exact (take2 (bpc25 ops) x y (false::s) r).join ih
    | true => exact (take2 (bpc25 ops) x y (true::s) r).join ih

theorem clear26 (x : Bits) (r : Bank) :
    Route (batchCode ops) ⟨26,x::r⟩ (x.length+1)
      ⟨0,[]::r⟩ := by
  induction x with
  | nil => exact take0 (bpc26 ops) [] r
  | cons b s ih =>
    rw [List.length_cons,Nat.add_comm (Nat.succ s.length) 1]
    cases b with
    | false => exact (take0 (bpc26 ops) (false::s) r).join ih
    | true => exact (take0 (bpc26 ops) (true::s) r).join ih

theorem recordBits (t x y b u v z w : Bits) (r : Bank) :
    Route (batchCode ops) ⟨21,t::x::y::b::u::v::frame z w::r⟩ (3*x.length+1)
      ⟨25,t::[]::y::b::u::v::frame (rev x z) w::r⟩ := by
  induction x generalizing z with
  | nil => exact take1 (bpc21 ops) t [] _
  | cons a x ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (3*x.length),Nat.add_assoc]
    have e := take1 (bpc21 ops) t (a::x) (y::b::u::v::frame z w::r)
    have j := push6 (bpc24 ops) t x y b u v (a::frame z w) r
    cases a with
    | false => exact ((e.join (push6 (bpc22 ops) t x y b u v _ r)).join j).join (ih (false::z))
    | true => exact ((e.join (push6 (bpc23 ops) t x y b u v _ r)).join j).join (ih (true::z))

def saveTime (t x y : Nat) := 1+(3*x+1)+(y+1)+(t+1)

theorem saveCall (t x y b u v w : Bits) (r : Bank) :
    Route (batchCode ops) ⟨20,t::x::y::b::u::v::w::r⟩ (saveTime t.length x.length y.length)
      ⟨0,[]::[]::[]::b::u::v::frame (rev x []) w::r⟩ :=
  (((push6 (bpc20 ops) t x y b u v w r).join (recordBits ops t x y b u v [] w r)).join
    (clear25 ops t [] y _)).join (clear26 ops t _)
#print axioms clear19
#print axioms clear25
#print axioms clear26
#print axioms recordBits
#print axioms saveCall
end SatReview.Gen.Hist.VM
