import DeclareMachine
namespace SatReview.Gen.Hist.VM
open Names
def satClock : Clock := ⟨33,1⟩
def satVerifier := machine satCode 4 satClock

theorem satBound (x w : Bits) :
    unpackCost x.length + allowance x 7 ≤ satClock.bound (paired x w).length := by
  have e := (pairSize x w).left
  have u := Nat.add_le_add (unpackBound e)
    (Nat.add_le_add (Nat.mul_le_mul_left 16 (Nat.le_trans e (Nat.le_succ _)))
      (Nat.mul_le_mul_left 7 (Nat.zero_lt_succ (paired x w).length)))
  rw [Nat.mul_one,← Rank.addProduct,← Rank.addProduct] at u
  unfold Clock.bound satClock
  dsimp only
  rw [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  exact u

theorem satVerifierLaw (x w b : Bits) :
    accepts satVerifier (paired x w) b ↔ verifies x w := by
  cases satParse w x with
  | intro v a =>
    have h := deterministicRun satClock (satBound x w) (Solves.lead (satSplit x w) a.left) b
    unfold accepts satVerifier
    rw [h]
    exact a.right

theorem verifiesIff (x w : Bits) :
    verifies x w ↔ ∃ g : CNF w.length, x = putCNF g [] ∧ Width g ∧ Accept g (readBit w) := by
  constructor
  · intro h
    cases h with
    | intro t v =>
      cases v.right with
      | intro g e => exact ⟨g,v.left.trans (congrArg (unary w.length) e.left),e.right⟩
  · intro h
    cases h with
    | intro g v => exact ⟨_,v.left,g,rfl,v.right⟩

def satLanguage (x : Bits) := ∃ (n : Nat) (g : CNF n), x = putCNF g [] ∧ Width g ∧ Has g

theorem verifierSound (x w b : Bits) (h : accepts satVerifier (paired x w) b) : satLanguage x := by
  cases (verifiesIff x w).mp ((satVerifierLaw x w b).mp h) with
  | intro g z => exact ⟨w.length,g,z.left,z.right.left,_,(finiteSat g _).mpr z.right.right⟩
#print axioms satBound
#print axioms satVerifierLaw
#print axioms verifiesIff
#print axioms verifierSound
end SatReview.Gen.Hist.VM
