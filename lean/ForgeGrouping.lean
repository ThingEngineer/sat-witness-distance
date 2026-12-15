import ForgeOrder
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
variable {n : Nat}
def selectKey (j : Nat) : List (Entry n) → Group n → Group n
  | [],u => u
  | e::es,u => selectKey j es (if key e.fst = j then e.snd::u else u)
def keysFit (es : List (Entry n)) (s : Nat) := ∀ e, e ∈ es → key e.fst < s

theorem collectKeys (a : Bins n) (es : List (Entry n)) (h : keysFit es a.size) (j : Nat) :
    (es.foldl place a).size = a.size ∧
      Gen.bucket (es.foldl place a) j = selectKey j es (Gen.bucket a j) := by
  induction es generalizing a with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    have l := h e (List.Mem.head _)
    have u : (place a e).size = a.size := by
      unfold Array.size
      rw [placeSet _ _ l,setLength]
    have v : Gen.bucket (place a e) j =
        if key e.fst = j then e.snd::Gen.bucket a j else Gen.bucket a j := by
      unfold Gen.bucket
      rw [placeSet _ _ l,getSet _ _ _ _ _ l]
      cases decEq (key e.fst) j with
      | isTrue p => cases p; rw [if_pos rfl,if_pos rfl]; rfl
      | isFalse p => rw [if_neg p,if_neg p]
    have z := ih (place a e) (fun x t => by rw [u]; exact h x (List.Mem.tail _ t))
    rw [v] at z
    exact ⟨z.left.trans u,z.right⟩

theorem inRoom (xs : Bus) : keysFit (entries xs) (Gen.room xs) := by
  intro e h
  rw [← (entryLaw xs e).mp h]
  exact (enoughRoom xs 0).right _ e.snd.isLt

theorem positionList (xs : Bus) (j : Nat) :
    (groupArray xs).size = Gen.room xs ∧
      Gen.bucket (groupArray xs) j = selectKey j (entries xs) [] := by
  have h : keysFit (entries xs) (initBins xs).size := by
    rw [initLength]
    exact inRoom xs
  have t := collectKeys (initBins xs) (entries xs) h j
  rw [initEmpty] at t
  exact ⟨t.left.trans (initLength xs),t.right⟩
#print axioms collectKeys
#print axioms inRoom
#print axioms positionList
end SatReview.Gen.Hist.VM.Forge
