import ForgeBins
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
variable {d : Nat} (xs : Bus)
theorem keyWalk (l : xs.length ≤ d) (v : Gen.room xs ≤ d)
    (k : Nat) (h : k ≤ (groupArray xs).size) (s t m : Bits) (r : Bank) :
    Walk d 13 keyPass k
      (rowState (entries xs) 0 (markers k s) t m r)
      (rowState (entries xs) k s (back (through (groupArray xs) k h) t) m r) := by
  induction k generalizing s with
  | zero => exact Walk.nil _ _ _ _
  | succ k ih =>
    have u := Nat.le_of_succ_le h
    have a := ih u (true::s)
    have z := positionList xs k
    have e := Nat.le_trans (Nat.le_of_eq z.left) v
    have p := perKey l (entries xs) k (entryOrder xs)
      (fun x y => Nat.lt_of_lt_of_le (inRoom xs x y) v) (Nat.le_trans (Nat.le_of_eq (entryCount xs)) l)
      (Nat.le_trans u e) s (back (through (groupArray xs) k u) t) m r
    rw [markersSucc] at a
    rw [throughStep,z.right]
    exact a.append p

theorem ringsWalk (l : xs.length ≤ d) (v : Gen.room xs ≤ d) (t m : Bits) (r : Bank) :
    Walk d 13 keyPass (Gen.room xs)
      (rowState (entries xs) 0 (markers (Gen.room xs) [false]) t m r)
      (rowState (entries xs) (Gen.room xs) [false] (back (allCycles xs) t) m r) := by
  have a := keyWalk xs l v _ (Nat.le_refl _) [false] t m r
  unfold through at a
  rw [← collectList,(positionList xs 0).left] at a
  exact a
#print axioms keyWalk
#print axioms ringsWalk
end SatReview.Gen.Hist.VM.Forge
