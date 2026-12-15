import Relocation
namespace SatReview.Gen.Hist.VM
open Names
-- Turn one counter token into |x|+1 tokens, without changing the input.
def multiplyBlock : Listing :=
  [.take 2 9 1 1, .take 0 5 2 3, .put 1 false 4, .put 1 true 4, .put 3 false 1,
   .put 3 false 6, .take 1 0 7 8, .put 0 false 6, .put 0 true 6,
   .take 3 11 10 10, .put 2 false 9]

variable {P : Listing} {p : Nat}
theorem pull3 {e z o : Nat} (h : At P p (.take 3 e z o)) (w x y a : Bits) (r : Bank) :
    Route P ⟨p,w::x::y::a::r⟩ 1 ⟨popNext a e z o,w::x::y::a.drop 1::r⟩ :=
  Route.one (Step.take [w,x,y] a r h)
theorem push3 {j : Nat} {v : Bool} (h : At P p (.put 3 v j)) (w x y a : Bits) (r : Bank) :
    Route P ⟨p,w::x::y::a::r⟩ 1 ⟨j,w::x::y::(v::a)::r⟩ :=
  Route.one (Step.put [w,x,y] a r h)

theorem copyClock (x y z : Bits) (k : Nat) (r : Bank) :
    Route multiplyBlock ⟨1,x::y::z::tally k::r⟩ (3*x.length+2)
      ⟨6,[]::rev x y::z::tally (k+(x.length+1))::r⟩ := by
  induction x generalizing y k with
  | nil =>
    exact (take0 (P:=multiplyBlock) (p:=1) (e:=5) (z:=2) (o:=3) rfl [] _).join
      (push3 (show At multiplyBlock 5 (.put 3 false 6) from rfl) [] y z (tally k) r)
  | cons b x ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (3*x.length),Nat.add_assoc,
      Nat.succ_eq_add_one x.length,← Nat.add_assoc k (x.length+1),Nat.add_right_comm k (x.length+1) 1]
    have a := take0 (show At multiplyBlock 1 (.take 0 5 2 3) from rfl) (b::x) (y::z::tally k::r)
    have j := push3 (show At multiplyBlock 4 (.put 3 false 1) from rfl) x (b::y) z (tally k) r
    cases b with
    | false =>
      exact ((a.join (put1 (show At multiplyBlock 2 (.put 1 false 4) from rfl) x y _)).join j).join (ih _ (k+1))
    | true =>
      exact ((a.join (put1 (show At multiplyBlock 3 (.put 1 true 4) from rfl) x y _)).join j).join (ih _ (k+1))
#print axioms pull3
#print axioms push3
#print axioms copyClock
end SatReview.Gen.Hist.VM
