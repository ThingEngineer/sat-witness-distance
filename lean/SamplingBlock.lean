import CounterRun
namespace SatReview.Gen.Hist.VM
open Names
-- Count down on register 2, collect fresh bits on 1, restore their order on 2.
def sampler : Listing :=
  [.take 2 4 1 1, .flip 2 3, .put 1 false 0, .put 1 true 0,
   .take 1 7 5 6, .put 2 false 4, .put 2 true 4]

def drawing (p : Nat) (x y : Bits) (d : Nat) (r : Bank) : Config :=
  ⟨p,x::y::tally d::r⟩

def drawn (p : Nat) (x b : Bits) (r : Bank) : Config := ⟨p,x::[]::b::r⟩

theorem restoreDraw (x y z : Bits) (r : Bank) :
    Route sampler ⟨4,x::y::z::r⟩ (2*y.length+1) (drawn 7 x (rev y z) r) := by
  induction y generalizing z with
  | nil => exact take1 (show At sampler 4 (.take 1 7 5 6) from rfl) x [] (z::r)
  | cons b y ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*y.length),Nat.add_assoc]
    have a := take1 (show At sampler 4 (.take 1 7 5 6) from rfl) x (b::y) (z::r)
    cases b with
    | false =>
      exact (a.join (put2 (show At sampler 5 (.put 2 false 4) from rfl) x y z r)).join (ih _)
    | true =>
      exact (a.join (put2 (show At sampler 6 (.put 2 true 4) from rfl) x y z r)).join (ih _)

variable {P : Listing} {p : Nat}

theorem saveDraw (l : Includes P p sampler) (x y : Bits) (d : Nat) (r : Bank) (v : Bool) :
    Route P ⟨if v then p+3 else p+2,x::y::tally d::r⟩ 1 (drawing p x (v::y) d r) := by
  cases v with
  | false => exact shiftRoute l (put1 (show At sampler 2 (.put 1 false 0) from rfl) x y _)
  | true => exact shiftRoute l (put1 (show At sampler 3 (.put 1 true 0) from rfl) x y _)
#print axioms restoreDraw
#print axioms saveDraw
end SatReview.Gen.Hist.VM
