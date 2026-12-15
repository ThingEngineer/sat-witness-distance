import ForgeNoHeaders
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
theorem blankKey {n : Nat} (es : List (Entry n)) (j : Nat) (h : keysFit es j) :
    selectKey j es [] = [] := by
  induction es with
  | nil => rfl
  | cons x xs ih =>
    rw [selectKey,if_neg (Nat.ne_of_lt (h x (List.Mem.head _)))]
    exact ih (fun y k => h y (List.Mem.tail _ k))

theorem paddedWalk {d : Nat} (xs : Bus) (l : xs.length ≤ d)
    (k : Nat) (h : Gen.room xs ≤ k) (v : k ≤ d) (s t m : Bits) (r : Bank) :
    Walk d 13 keyPass k
      (rowState (entries xs) 0 (markers k s) t m r)
      (rowState (entries xs) k s (back (allCycles xs) t) m r) := by
  induction h generalizing s with
  | refl =>
    have a := keyWalk xs l v _ (Nat.le_refl _) s t m r
    unfold through at a
    rw [← collectList,(positionList xs 0).left] at a
    exact a
  | @step j hj ih =>
    have u := Nat.le_of_succ_le v
    have a := ih u (true::s)
    have p : keysFit (entries xs) j := fun x y => Nat.lt_of_lt_of_le (inRoom xs x y) hj
    have b := perKey l (entries xs) j (entryOrder xs)
      (fun x y => Nat.lt_of_lt_of_le (p x y) u) (Nat.le_trans (Nat.le_of_eq (entryCount xs)) l)
      u s (back (allCycles xs) t) m r
    rw [markersSucc] at a
    rw [blankKey _ _ p] at b
    exact a.append b
#print axioms blankKey
#print axioms paddedWalk
end SatReview.Gen.Hist.VM.Forge
