import AffineCells
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
def writeIndex (s : Bool) : Listing :=
  [.take (addr s) 3 1 1, .put 7 false 2, .put 4 true 0,
   .take 7 5 4 4, .put (addr s) false 3, .put 4 false 6]

variable (s : Bool) (x a b : Bits) (k : Nat) (y : Bits) (n d j : Nat) (r : Bank)

theorem indexOnes (l : Nat) :
    Route (writeIndex s) ⟨0,slots s x a b k y n d (tally l) j r⟩ (3*n+1)
      ⟨3,slots s x a b k (marksOut n y) 0 d (tally (n+l)) j r⟩ := by
  have h : At (writeIndex s) 0 (.take (addr s) 3 1 1) := rfl
  induction n generalizing y l with
  | zero =>
    rw [Nat.zero_add l]
    exact exhausted h x a b k y d _ j r
  | succ n ih =>
    have z := decrease h x a b k y n d (tally l) j r
    have t := push7 (show At (writeIndex s) 1 (.put 7 false 2) from rfl) x a b (tally k) y
      (tally (first s n d)) (tally (other s n d)) (tally l) (tally j::r)
    have u := push4 (show At (writeIndex s) 2 (.put 4 true 0) from rfl) x a b (tally k) y
      (tally (first s n d)::tally (other s n d)::tally (l+1)::tally j::r)
    rw [Nat.mul_succ,Nat.add_comm (3*n),Nat.add_assoc,Nat.succ_add n l]
    exact ((z.join t).join u).join (ih _ (l+1))

theorem indexRestore (l : Nat) :
    Route (writeIndex s) ⟨3,slots s x a b k y l d (tally n) j r⟩ (2*n+1)
      ⟨5,slots s x a b k y (n+l) d [] j r⟩ := by
  have h : At (writeIndex s) 3 (.take 7 5 4 4) := rfl
  induction n generalizing l with
  | zero =>
    rw [Nat.zero_add l]
    exact pull7 h x a b _ y _ _ [] _
  | succ n ih =>
    have z := pull7 h x a b (tally k) y (tally (first s l d)) (tally (other s l d))
      (tally (n+1)) (tally j::r)
    have u := increase (show At (writeIndex s) 4 (.put (addr s) false 3) from rfl)
      x a b k y l d (tally n) j r
    rw [Nat.mul_succ,Nat.add_comm (2*n),Nat.add_assoc,Nat.succ_add n l]
    exact (z.join u).join (ih (l+1))

def indexCost (n : Nat) := 3*n+1+(2*n+1)+1

theorem indexRun :
    Runs (writeIndex s) (slots s x a b k y n d [] j r) (indexCost n)
      (slots s x a b k (unaryOut n y) n d [] j r) := by
  have z := indexOnes s x a b k y n d j r 0
  have u := indexRestore s x a b k (marksOut n y) n d j r 0
  exact (z.join u).join (push4 (show At (writeIndex s) 5 (.put 4 false 6) from rfl)
    x a b _ (marksOut n y) _)
#print axioms indexOnes
#print axioms indexRestore
#print axioms indexRun
end SatReview.Gen.Hist.VM.Aff
