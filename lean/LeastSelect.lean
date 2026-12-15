import LeastLoop
namespace SatReview.Gen.Hist.VM.Least
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def code := each 13 Least.unit ;; wipe 7
def input (k : Nat) (xs : List Nat) (r : Bank) :=
  desk (ones k) (master k xs) (Roster.ticks (2^k)) [] r
def output (k : Nat) (xs : List Nat) (r : Bank) :=
  desk [] (master k xs) [] (best k xs (2^k) []) r
theorem correct {d k : Nat} (xs : List Nat) (r : Bank)
    (l : k ≤ d) (q : (master k xs).length ≤ d) (m : 2^k ≤ d) :
    Good d Least.code (Least.input k xs r) (Least.output k xs r) := by
  let w := best k xs (2^k) []
  have h := walk (2^k) xs [] r l q (Nat.le_refl _) (Nat.zero_le _)
  have z := Forge.Walk.exit (front k 0 xs) [] (w::r) h m
  have p : (Character.pointer k 0).length ≤ d := by
    rw [Character.pointer,Character.decLen,Direct.word,serializeLength]
    exact l
  dsimp only [state,front] at z
  rw [Character.startPoint] at z
  exact z.next (clearAt [[],[],[],[],[],[],[]] (Character.pointer k 0)
    ([]::[]::[]::[]::master k xs::[]::w::r) p)
theorem found {k : Nat} (xs : List Nat) (h : Walsh.triples (xs.length+1) < 2^k) :
    best k xs (2^k) [] = Direct.word k (chosen k xs (2^k)) := by
  have t : sumFirst (Triplet.collisions k xs) (2^k) < 2^k := by
    rw [Triplet.collisions,Walsh.blockedMass]
    exact h
  exact if_pos (Walsh.freeFound t).left
#print axioms correct
#print axioms found
end SatReview.Gen.Hist.VM.Least
