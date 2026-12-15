import ScheduleExponent
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
-- Binary constants keep the fixed stage factor out of the code length
-- except for its bits. Execution pays for expanding it into unary.
def inject : Bool → Listing
  | false => twiceCode
  | true => connect twiceCode inc

def numberCode : Bits → Listing
  | [] => []
  | v::t => connect (numberCode t) (inject v)

def literal (n : Nat) := numberCode (digits n n)

theorem injectRun (h : Head) (s : Bits) (r : Bank) (v : Bool) (n : Nat) :
    Runs (inject v) (mem h n 0 s r) (twiceTime n+1) (mem h (bit v+2*n) 0 s r) := by
  have a := doubleRun h s r n
  cases v with
  | false =>
    rw [show bit false = 0 from rfl,Nat.zero_add]
    exact a.grow (Nat.le_succ _)
  | true =>
    rw [Nat.add_comm (bit true)]
    exact a.thenRun (incRun h s r _)

theorem numberRun (h : Head) (s : Bits) (r : Bank) (x : Bits) (n : Nat) (l : val x ≤ n) :
    Runs (numberCode x) (mem h 0 0 s r) ((twiceTime n+1)*x.length) (mem h (val x) 0 s r) := by
  induction x with
  | nil => exact Route.stay _
  | cons v x ih =>
    have a : val x ≤ 2*val x := by
      have q := Nat.mul_le_mul_right (val x) (show 1 ≤ 2 by decide)
      rw [Nat.one_mul] at q
      exact q
    have b := Nat.le_trans a (Nat.le_trans (Nat.le_add_left _ (bit v)) l)
    rw [List.length_cons,Nat.mul_succ]
    exact (ih b).thenRun ((injectRun h s r v _).grow (Nat.succ_le_succ (twiceMono b)))

theorem literalRun (h : Head) (s : Bits) (r : Bank) (n : Nat) :
    Runs (literal n) (mem h 0 0 s r) ((twiceTime n+1)*(digits n n).length) (mem h n 0 s r) := by
  have e := digitsVal (Nat.le_refl n)
  have a := numberRun h s r (digits n n) n (Nat.le_of_eq e)
  rw [e] at a
  exact a
#print axioms injectRun
#print axioms numberRun
#print axioms literalRun
end SatReview.Gen.Hist.VM.Schedule
