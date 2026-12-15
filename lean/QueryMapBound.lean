import QueryBitBound
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
def mapCap (D : Nat) := numCap D + ((numCap D+1)*D+1)
def smallMap (D : Nat) (m : MapData) := ∀ z, (putMap m z).length ≤ mapCap D + z.length

theorem gatherBound (f : Nat → Bool) (i j a : Nat) (h : a ∈ gather f i j) :
    a < i+j := by
  induction j generalizing i with
  | zero => cases h
  | succ j ih =>
    rw [gather] at h
    cases l : f i with
    | false =>
      rw [l,if_neg (by decide : ¬ false = true)] at h
      rw [Nat.add_succ,← Nat.succ_add]
      exact ih _ h
    | true =>
      rw [l,if_pos rfl] at h
      cases h with
      | head => exact Nat.succ_le_succ (Nat.le_add_right _ _)
      | tail _ v =>
        rw [Nat.add_succ,← Nat.succ_add]
        exact ih _ v

theorem storeBound {D u P : Nat} (a : u ≤ 2^D) (e : P ≤ D) (f : Nat → Bool) :
    smallMap D ⟨u,gather f 0 P⟩ := by
  intro z
  have x := listMaximum putNumber (numCap D) (gather f 0 P) z (by
    intro i h b
    have l := gatherBound f 0 P i h
    rw [Nat.zero_add] at l
    exact putBound (Nat.le_trans (Nat.le_trans (Nat.le_of_lt l) e)
      (Nat.le_of_lt (Walsh.expLarge _))) _)
  have t := Nat.mul_le_mul_left (numCap D+1) (Nat.le_trans (gatherShape f 0 P).left e)
  have v := Nat.le_trans x (Nat.add_le_add_right t _)
  have w := Nat.le_trans (putBound a (putList putNumber (gather f 0 P) z)) (Nat.add_le_add_left v _)
  rw [← Nat.add_assoc _ 1,← Nat.add_assoc] at w
  exact w
#print axioms gatherBound
#print axioms storeBound
end SatReview.Gen.Hist.VM.Query
