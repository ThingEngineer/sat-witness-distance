import StreamSearch
namespace SatReview.Gen.Hist.VM
open Names
-- Copy the leading run of ones to a unary countdown, including one extra level.
def roundHeader : Listing :=
  [.take 0 4 3 1, .put 3 false 2, .put 1 true 0, .put 0 false 4,
   .take 1 6 5 5, .put 0 true 4, .put 3 false 7]

def ones : Nat → Bits
  | 0 => []
  | n+1 => true::ones n

def roundState (p : Nat) (x b : Bits) (j : Nat) (r : Bank) : Config :=
  ⟨p,x::[]::b::tally j::r⟩

theorem unwindHeader (x b : Bits) (d k : Nat) (r : Bank) :
    Route roundHeader ⟨4,x::ones k::b::tally d::r⟩ (2*k+2)
      (roundState 7 (rev (ones k) x) b (d+1) r) := by
  induction k generalizing x with
  | zero =>
    exact (take1 (show At roundHeader 4 (.take 1 6 5 5) from rfl) x [] _).join
      (push3 (show At roundHeader 6 (.put 3 false 7) from rfl) x [] b _ r)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm (2*k),Nat.add_assoc]
    have a := take1 (show At roundHeader 4 (.take 1 6 5 5) from rfl) x (ones (k+1)) (b::tally d::r)
    exact (a.join (put0 (show At roundHeader 5 (.put 0 true 4) from rfl) x _)).join (ih _)

theorem roundWalk (x b : Bits) (k d : Nat) (r : Bank) :
    Route roundHeader ⟨0,x::ones k::b::tally d::r⟩ (5*leading x+(2*k+4))
      (roundState 7 (rev (ones k) x) b (leading x+d+1) r) := by
  have h : At roundHeader 0 (.take 0 4 3 1) := rfl
  induction x generalizing k d with
  | nil =>
    have z := (take0 h [] _).join (unwindHeader [] b d k r)
    rw [show leading [] = 0 from rfl,Nat.zero_add d,Nat.mul_zero,Nat.zero_add]
    rw [Nat.add_comm 1] at z
    exact z.weaken (Nat.le_succ _)
  | cons v x ih =>
    have a := take0 h (v::x) (ones k::b::tally d::r)
    cases v with
    | false =>
      have z := (a.join (put0 (show At roundHeader 3 (.put 0 false 4) from rfl) x _)).join
        (unwindHeader (false::x) b d k r)
      rw [show leading (false::x) = 0 from rfl,Nat.zero_add d,Nat.mul_zero,Nat.zero_add]
      rw [Nat.add_comm (1+1)] at z
      exact z
    | true =>
      have u := push3 (show At roundHeader 1 (.put 3 false 2) from rfl) x (ones k) b (tally d) r
      have v := put1 (show At roundHeader 2 (.put 1 true 0) from rfl) x (ones k) (b::tally (d+1)::r)
      have z := ((a.join u).join v).join (ih (k+1) (d+1))
      rw [leading,Nat.mul_succ,Nat.succ_add (leading x) d,Nat.add_right_comm (5*leading x) 5]
      rw [Nat.add_comm (1+1+1),Nat.mul_succ] at z
      exact z
#print axioms unwindHeader
#print axioms roundWalk
end SatReview.Gen.Hist.VM
