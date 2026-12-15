import ExplicitVotes
namespace SatReview.Gen.Hist.Walsh
open Names
-- One orientation bit, then L² pairs of disjoint addresses.
def addressBits (d L : Nat) := (addressWidth d + addressWidth d)*square L + 1

def periodCap (d L : Nat) := (square (4*triples (d+1)))^square L * 2

theorem packedBits {e : Nat} (g : CNF (e+1)) (d L : Nat) :
    (instanceFor g d L).r = addressBits d L := by
  have eq : (instanceFor g d L).r = packedLength (explicitAxis d) (explicitAxis d) (square L) := rfl
  rw [eq]
  rw [packedLength,(explicitMoments d).right.left]
  rfl

theorem periodBound (d L : Nat) : 2^addressBits d L ≤ periodCap d L := by
  have h := explicitPeriod d
  rw [periodXY,(explicitMoments d).right.left,← powJoin] at h
  rw [addressBits,Nat.pow_succ,← powerRepeat]
  exact Nat.mul_le_mul_right 2 (powBaseLe (Nat.le_of_lt h) (square L))

theorem directBound {d L n : Nat} (h : ¬ addressBits d L ≤ n) :
    2^n < 2^addressBits d L ∧ 2^n ≤ periodCap d L := by
  have hn : n < addressBits d L := (Nat.lt_or_ge n (addressBits d L)).elim id (fun e => False.elim (h e))
  have u := powMono (show n+1 ≤ addressBits d L from hn)
  rw [Nat.pow_succ,Nat.mul_succ,Nat.mul_one] at u
  have a := Nat.add_lt_add_left (powPos n) (2^n)
  rw [Nat.add_zero] at a
  have t := Nat.lt_of_lt_of_le a u
  exact ⟨t,Nat.le_trans (Nat.le_of_lt t) (periodBound d L)⟩
#print axioms packedBits
#print axioms periodBound
#print axioms directBound
end SatReview.Gen.Hist.Walsh
