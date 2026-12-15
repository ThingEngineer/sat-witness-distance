import CharacterColumn
namespace SatReview.Gen.Hist.VM.Character
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def codes (k : Nat) : List Nat → Bits
  | [] => [false]
  | a::as => tokenAt k a (Character.codes k as)
def values (k t : Nat) (v : Nat → Nat) (tail : List Nat) :=
  tail.map (fun j => Walsh.character k (v j) t)
def agree (as : List Nat) (v : Nat → Nat) := ∀ i, i < as.length → Walsh.readCodes as i = v i
theorem rowOk {d k : Nat} (t : Nat) (as : List Nat) (v : Nat → Nat) (tail : List Nat)
    (r : Bank) (h : agree as v) (l : k ≤ d) :
    Forge.Walk d 1 column as.length
      (desk (values k t v tail) (Character.codes k as) (Direct.word k t) r)
      (desk (values k t v (List.range.loop as.length tail)) [false] (Direct.word k t) r) := by
  induction as generalizing tail with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons a xs ih =>
    have e := h xs.length (Nat.lt_succ_self _)
    rw [Walsh.readCodes,if_pos rfl] at e
    have b : agree xs v := by
      intro j hj
      have c := h j (Nat.lt_trans hj (Nat.lt_succ_self _))
      rw [Walsh.readCodes,if_neg (Nat.ne_of_lt hj)] at c
      exact c
    have z := columnOk a t (values k t v tail) (Character.codes k xs) r l
    rw [e] at z
    have w := z.append (ih (xs.length::tail) b)
    rw [Nat.add_comm 1,← e] at w
    exact w
#print axioms rowOk
end SatReview.Gen.Hist.VM.Character
