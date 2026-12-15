import SelectBoundary
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
-- Extract the deterministic path up to (but excluding) the halt.
theorem escape {P : Listing} {s : Config} {n t : Nat} {f : Event}
    (a : Solves P s n t f) (z : t = 0) :
    ∃ u : Config, Route P s n u ∧ At P u.pc (.halt (f [])) := by
  induction a with
  | @halt p t xs f v l e =>
    refine ⟨⟨p,xs⟩,(Route.stay _).weaken (Nat.zero_le _),?_⟩
    rw [e [] z.symm]
    exact l
  | lead r _ ih =>
    cases ih z with
    | intro u b => exact ⟨u,r.join b.left,b.right⟩
  | branch => cases z
  | weaken _ l ih =>
    cases ih z with
    | intro u b => exact ⟨u,b.left.weaken l,b.right⟩

theorem bankSize {P : Listing} {s u : Config} {n : Nat}
    (a : Route P s n u) : u.data.length = s.data.length := by
  induction a with
  | stay => rfl
  | one h =>
    cases h <;> dsimp only <;> rw [lenCat,lenCat] <;> rfl
  | join _ _ i j => exact j.trans i
  | weaken _ _ i => exact i

def test (y w : Bits) := (run satVerifier (paired y w) []).fst

theorem verdict (y w : Bits) :
    ∃ p a b c d e, Route satCode (declareState 11 w y []) (allowance y 7)
      ⟨p,[a,b,c,d,e]⟩ ∧ At satCode p (.halt (test y w)) := by
  cases satParse w y with
  | intro v q =>
    have h : v = test y w := by
      have l : v = true ↔ test y w = true := q.right.trans (satVerifierLaw y w []).symm
      cases v <;> cases k : test y w <;> rw [k] at l
      · cases l.mpr rfl
      · cases l.mp rfl
    cases escape q.left rfl with
    | intro u r =>
      have e := bankSize r.left
      cases u with
      | mk p xs =>
        have l : xs.length = 5 := e
        cases xs with
        | nil => cases l
        | cons a t =>
          cases t with
          | nil => cases l
          | cons b t =>
            cases t with
            | nil => cases l
            | cons c t =>
              cases t with
              | nil => cases l
              | cons d t =>
                cases t with
                | nil => cases l
                | cons f t =>
                  cases t with
                  | cons => cases l
                  | nil =>
                    rw [← h]
                    exact ⟨p,a,b,c,d,f,r.left,r.right⟩
#print axioms escape
#print axioms bankSize
#print axioms verdict
end SatReview.Gen.Hist.VM.Direct
