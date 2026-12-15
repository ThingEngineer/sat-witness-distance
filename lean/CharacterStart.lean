import CharacterStream
namespace SatReview.Gen.Hist.VM.Character
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def fill := each 3 (put 4 true)
theorem filling (d k : Nat) (r : Bank) :
    Forge.Walk d 3 (put 4 true) k ([]::[]::[]::Roster.ticks k::[]::r)
      ([]::[]::[]::[false]::ones k::r) := by
  have u (n j : Nat) :
      Forge.Walk d 3 (put 4 true) n ([]::[]::[]::Roster.ticks n::ones j::r)
        ([]::[]::[]::[false]::ones (n+j)::r) := by
    induction n generalizing j with
    | zero => rw [Nat.zero_add]; exact Forge.Walk.nil _ _ _ _
    | succ n ih =>
      have h := once [[],[],[]] (Roster.ticks n) (ones j::r)
        (write d [[],[],[],Roster.ticks n] (ones j) r true)
      have m := h.append (ih (j+1))
      rw [Nat.add_comm 1] at m
      rw [Nat.succ_add]
      exact m
  exact u k 0
def input (k : Nat) (as : List Nat) (r : Bank) :=
  []::[]::[]::Roster.ticks k::[]::[]::Character.codes k as::[]::Roster.ticks (2^k)::r
def setup := fill ;; put 7 false
theorem prepare {d k : Nat} (as : List Nat) (r : Bank) (l : k ≤ d) :
    Good d Character.setup (Character.input k as r)
      (front k as (2^k) [] ++ (Roster.ticks (2^k)::r)) := by
  let u := Roster.ticks (2^k)::r
  let a := Character.codes k as
  have b := Forge.Walk.exit [[],[],[]] [] (ones k::[]::a::[]::u)
    (filling d k ([]::a::[]::u)) l
  rw [front,startPoint]
  exact b.next (write d [[],[],[],[],ones k,[],a] [] u false)
#print axioms filling
#print axioms prepare
end SatReview.Gen.Hist.VM.Character
