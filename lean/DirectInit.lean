import DirectUnsave
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
def header (x y b j t : Bits) (k : Nat) (r : Bank) :=
  []::y::[]::[]::[]::x::t::b::j::ones k::[]::r

theorem startWord (x y b j t : Bits) (k : Nat) (r : Bank) :
    Route code ⟨9,header x y b j t k r⟩ (3*y.length+1)
      ⟨16,header x [] b j (rev y t) (k+leading y) r⟩ := by
  induction y generalizing t k with
  | nil => exact take1 tag9 [] [] _
  | cons v y ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (3*y.length),Nat.add_assoc]
    have l := take1 tag9 [] (v::y) ([]::[]::[]::x::t::b::j::ones k::[]::r)
    cases v with
    | true =>
      have e : k+leading (true::y) = k+1+leading y := (Nat.succ_add k (leading y)).symm
      rw [e]
      exact ((l.join (push6 tag11 [] y [] [] [] x t _)).join
        (push9 tag12 [] y [] [] [] x (true::t) b j (ones k) _)).join (ih (true::t) (k+1))
    | false =>
      have a := (l.join (push6 tag10 [] y [] [] [] x t _)).join
        (move13 [] y [] [] [] x (false::t) (b::j::ones k::[]::r))
      exact a.weaken (Nat.add_le_add (by decide) (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (by decide)) _))

def setup (x y b j : Nat) := 2*x+1+(2*b+1)+(2*j+1)+(3*y+1)

theorem setupRun (x y b : Bits) (j k : Nat) :
    Route code (sliced 0 x y b j (zeros (k+5))) (setup x.length y.length b.length j)
      ⟨16,bank x y b (tally j) (ones (leading y)) (zeros k)⟩ := by
  have h := startWord (rev x []) y (rev b []) (rev (tally j) []) [] 0 (zeros k)
  rw [Nat.zero_add] at h
  have z := (((move0 x y b (tally j) [] [] (zeros (k+5))).join
    (move3 [] y b (tally j) [] (rev x []) [] [] (zeros (k+3)))).join
    (move6 [] y [] (tally j) [] (rev x []) [] (rev b []) [] (zeros (k+2)))).join h
  rw [tallyLen] at z
  exact z
#print axioms startWord
#print axioms setupRun
end SatReview.Gen.Hist.VM.Direct
