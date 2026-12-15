import AffineLadder
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
def scanCode (s : Bool) : Listing :=
  [.take 0 4 3 1, .put 7 true 2, .put (addr s) false 0,
   .put 0 false 4, .take 7 6 5 5, .put 0 true 4]

variable (s : Bool) (x a b : Bits) (k : Nat) (y : Bits) (n d j : Nat) (r : Bank)

theorem scanBack (l : Nat) :
    Route (scanCode s) ⟨4,slots s x a b k y n d (ones l) j r⟩ (2*l+1)
      ⟨6,slots s (rev (ones l) x) a b k y n d [] j r⟩ := by
  have t : At (scanCode s) 4 (.take 7 6 5 5) := rfl
  induction l generalizing x with
  | zero => exact pull7 t x a b _ y _ _ [] _
  | succ l ih =>
    rw [Nat.mul_succ,Nat.add_comm (2*l),Nat.add_assoc]
    have u := pull7 t x a b (tally k) y (tally (first s n d)) (tally (other s n d))
      (ones (l+1)) (tally j::r)
    exact (u.join (put0 (show At (scanCode s) 5 (.put 0 true 4) from rfl) x _)).join (ih _)

theorem scanPrefix (l : Nat) :
    Route (scanCode s) ⟨0,slots s x a b k y n d (ones l) j r⟩ (5*leading x+(2*l+3))
      ⟨6,slots s (rev (ones l) x) a b k y (leading x+n) d [] j r⟩ := by
  have t : At (scanCode s) 0 (.take 0 4 3 1) := rfl
  induction x generalizing l n with
  | nil =>
    have h := (take0 t [] _).join (scanBack s [] a b k y n d j r l)
    rw [show leading [] = 0 from rfl,Nat.zero_add n,Nat.mul_zero,Nat.zero_add]
    rw [Nat.add_comm 1] at h
    exact h.weaken (Nat.le_succ _)
  | cons v x ih =>
    have t0 := take0 t (v::x) (a::b::tally k::y::tally (first s n d)::tally (other s n d)::ones l::tally j::r)
    cases v with
    | false =>
      have h := (t0.join (put0 (show At (scanCode s) 3 (.put 0 false 4) from rfl) x _)).join
        (scanBack s (false::x) a b k y n d j r l)
      rw [show leading (false::x) = 0 from rfl,Nat.zero_add n,Nat.mul_zero,Nat.zero_add]
      rw [Nat.add_comm (1+1)] at h
      exact h
    | true =>
      have u := push7 (show At (scanCode s) 1 (.put 7 true 2) from rfl) x a b (tally k) y
        (tally (first s n d)) (tally (other s n d)) (ones l) (tally j::r)
      have z := increase (show At (scanCode s) 2 (.put (addr s) false 0) from rfl)
        x a b k y n d (ones (l+1)) j r
      have h := ((t0.join u).join z).join (ih (n+1) (l+1))
      rw [leading,Nat.mul_succ,Nat.succ_add (leading x) n,Nat.add_right_comm (5*leading x) 5]
      rw [Nat.add_comm (1+1+1),Nat.mul_succ] at h
      exact h

def scanCost (n : Nat) := 5*n+3
theorem scanRun :
    Runs (scanCode s) (slots s x a b k y n d [] j r) (scanCost (leading x))
      (slots s x a b k y (leading x+n) d [] j r) := scanPrefix s x a b k y n d j r 0
#print axioms scanBack
#print axioms scanPrefix
#print axioms scanRun
end SatReview.Gen.Hist.VM.Aff
