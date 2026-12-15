import TripletVerdict
namespace SatReview.Gen.Hist.VM.Least
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def chosen (k : Nat) (xs : List Nat) (n : Nat) :=
  Walsh.freeIndex (Triplet.collisions k xs) n
def best (k : Nat) (xs : List Nat) (n : Nat) (u : Bits) :=
  if chosen k xs n < n then Direct.word k (chosen k xs n) else u
def select (v : Bool) (x u : Bits) := if v then x else u
theorem flag (k : Nat) (xs : List Nat) (n : Nat) (u : Bits) :
    Least.select (Triplet.accepts k n (0::xs)) (Direct.word k n) u =
      if Triplet.collisions k xs n = 0 then Direct.word k n else u := by
  have h := Triplet.verdict k n xs
  cases v : Triplet.accepts k n (0::xs) with
  | true => rw [if_pos (h.mp v)]; rfl
  | false =>
    have t : Triplet.collisions k xs n ≠ 0 := by
      intro p
      have z := h.mpr p
      rw [v] at z
      cases z
    rw [if_neg t]
    rfl
theorem step (k : Nat) (xs : List Nat) (n : Nat) (u : Bits) :
    best k xs (n+1) u = best k xs n
      (Least.select (Triplet.accepts k n (0::xs)) (Direct.word k n) u) := by
  rw [flag,best,best,chosen,chosen,Walsh.freeIndex]
  dsimp only
  cases Nat.lt_or_ge (Walsh.freeIndex (Triplet.collisions k xs) n) n with
  | inl h => rw [if_pos h,if_pos (Nat.lt_trans h (Nat.lt_succ_self n)),if_pos h]
  | inr h =>
    rw [if_neg (fun e => Nat.not_le_of_gt e h),if_neg (fun e => Nat.not_le_of_gt e h)]
    cases decEq (Triplet.collisions k xs n) 0 with
    | isTrue p => rw [if_pos p,if_pos (Nat.lt_succ_self n),if_pos p]
    | isFalse p => rw [if_neg p,if_neg (Nat.lt_irrefl _),if_neg p]
#print axioms flag
#print axioms step
end SatReview.Gen.Hist.VM.Least
