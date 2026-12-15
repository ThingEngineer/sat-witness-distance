import InterpreterRun
namespace SatReview.Gen.Hist.VM
open Names
-- On unary(n) ++ input ++ witness, split the first n bits and leave the tail intact.
def unpackCode (entry : Nat) : Listing :=
  [.take 0 9 2 1, .put 1 false 0, .take 1 6 3 3, .take 0 9 4 5,
   .put 2 false 2, .put 2 true 2, .take 2 entry 7 8, .put 1 false 6, .put 1 true 6]

def tally : Nat → Bits
  | 0 => []
  | n+1 => false::tally n

variable {P : Listing} {entry : Nat}

theorem headerWalk (h : Placed P 0 (unpackCode entry)) (n k : Nat) (b : Bits) (r : Bank) :
    Route P ⟨0,unary n b::tally k::r⟩ (2*n+1) ⟨2,b::tally (n+k)::r⟩ := by
  induction n generalizing k with
  | zero =>
    rw [Nat.zero_add k]
    exact take0 (h 0 (.take 0 9 2 1) rfl) (false::b) _
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (2*n),Nat.add_assoc,Nat.succ_add n k]
    have a := take0 (h 0 (.take 0 9 2 1) rfl) (true::unary n b) (tally k::r)
    have t := put1 (h 1 (.put 1 false 0) rfl) (unary n b) (tally k) r
    exact (a.join t).join (ih (k+1))

theorem splitWalk (h : Placed P 0 (unpackCode entry)) (x w y : Bits) (r : Bank) :
    Route P ⟨2,(x++w)::tally x.length::y::r⟩ (3*x.length+1)
      ⟨6,w::[]::rev x y::r⟩ := by
  induction x generalizing y with
  | nil => exact take1 (h 2 (.take 1 6 3 3) rfl) w [] (y::r)
  | cons v x ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (3*x.length),Nat.add_assoc]
    let u := x++w
    have a := take1 (h 2 (.take 1 6 3 3) rfl) (v::u) (false::tally x.length) (y::r)
    have b := take0 (h 3 (.take 0 9 4 5) rfl) (v::u) (tally x.length::y::r)
    cases v with
    | false =>
      exact ((a.join b).join (put2 (h 4 (.put 2 false 2) rfl) u (tally x.length) y r)).join (ih _)
    | true =>
      exact ((a.join b).join (put2 (h 5 (.put 2 true 2) rfl) u (tally x.length) y r)).join (ih _)
#print axioms headerWalk
#print axioms splitWalk
end SatReview.Gen.Hist.VM
