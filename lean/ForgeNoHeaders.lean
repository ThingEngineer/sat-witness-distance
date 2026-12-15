import ForgeMoveSigns
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def primeCount := put 13 false ;; put 13 true ;; put 13 true
def measure := primeCount ;; countCode ;; moveSigns
def bare (a e : Bits) (r : Bank) := measuring a [] [] e [] r
def ranged (a e : Bits) (n k : Nat) (r : Bank) :=
  rowBank a 0 [] (tally n::e::[]::markers k [false]::r)

theorem primeOk (d : Nat) (a e : Bits) (r : Bank) :
    Good d primeCount (bare a e r) (measuring a [] [] e [true,true,false] r) := by
  let w := [[],[],[],[],a,[],[],[],[],[],[],e,[]]
  exact (write d w [] r false).next
    ((write d w [false] r true).next (write d w [true,false] r true))

theorem measureOk {d : Nat} (a : Bits) (xs : Bus) (r : Bank)
    (h : a.length ≤ d) (l : xs.length ≤ d) (v : Gen.room xs ≤ d) :
    Good d measure (bare a (ownerBits xs) r)
      (ranged a (ownerBits xs) xs.length (keyLimit xs.length) r) := by
  let E := ownerBits xs
  let S := markers (keyLimit xs.length) [false]
  have k := countOk (entries xs) (d:=d)
    (fun x p => Nat.lt_of_lt_of_le (inRoom xs x p) v)
    (Nat.le_trans (Nat.le_of_eq (entryCount xs)) l) a [true,true,false] r
  have u : markers (2*xs.length) [true,true,false] = markers (keyLimit xs.length) [false] := by
    unfold keyLimit
    rw [markersSucc,markersSucc,Nat.add_comm 1,Nat.mul_succ]
  rw [entryCount,keysAreOwners,u] at k
  have q := moveSignsOk a ([]::[]::[]::[]::[]::tally xs.length::E::[]::S::r) h
  exact (primeOk d a E r).next (k.next q)
#print axioms primeOk
#print axioms measureOk
end SatReview.Gen.Hist.VM.Forge
