import ChunkSum
namespace SatReview.Gen.Hist
open Names
-- In the actual compiled address bus, wire j is converted bit offset+j.
structure BusWindow (d : Input) (off i : Nat) (xs : Signals) : Prop where
  pos : 0 < i
  scope : InScope allNames i xs
  entry : ∀ j, j < xs.length →
    off+j < d.r-1 ∧ xs.getD j root = aux (cutoff d+(off+j))

variable {d : Input} {off i m n : Nat} {xs : Signals}

theorem startWindow (d : Input) : BusWindow d 0 (converted d).next (addressBus d) := by
  refine ⟨busPos d,busScope d,?_⟩
  intro j l
  rw [busSize] at l
  rw [Nat.zero_add]
  exact ⟨l,(conversionIndex _ _ _).right j l⟩

theorem dropIndex (xs : Signals) (m j : Nat) (h : j < (xs.drop m).length) :
    m+j < xs.length := by
  induction m generalizing xs with
  | zero => rw [Nat.zero_add]; exact h
  | succ m ih =>
    cases xs with
    | nil => exact False.elim (Nat.not_lt_zero _ h)
    | cons _ ys =>
      rw [Nat.succ_add]
      exact Nat.succ_lt_succ (ih ys h)

theorem windowDrop (w : BusWindow d off i xs) (m : Nat) (e : i ≤ n) :
    BusWindow d (off+m) n (xs.drop m) := by
  refine ⟨Nat.lt_of_lt_of_le w.pos e,raiseScope (dropping w.scope m) e,?_⟩
  intro j l
  rw [dropAt,Nat.add_assoc]
  exact w.entry _ (dropIndex _ _ _ l)

theorem windowMatch (w : BusWindow d off i xs) (o : LayoutOK d)
    (l : m ≤ xs.length) {s t : Nat} (a : agreeBits m off s t) :
    InScope (equalAt (evenScore d s) (evenScore d t)) i (xs.take m) := by
  apply everyOfIndex _ root
  intro j hj
  rw [takeLen _ _ l] at hj
  have u := w.entry j (Nat.lt_of_lt_of_le hj l)
  have v := Names.inside w.scope j (d:=root) (available w.pos false).anchor
  rw [takeAt _ hj,u.right]
  rw [u.right] at v
  refine ⟨v.left,?_⟩
  have q : evenScore d s (cutoff d+(off+j)) = evenScore d t (cutoff d+(off+j)) := by
    rw [evenConverted o _ _ u.left,evenConverted o _ _ u.left,a j hj]
  exact q

theorem placedCarries (w : BusWindow d (m*n) i xs) (o : LayoutOK d) (v : Nat) :
    carries (evenScore d (placeChunk m n v)) xs v := by
  intro j hj
  have u := w.entry _ hj
  rw [u.right]
  have b := busCarries o (placeChunk m n v) (m*n+j) (by rw [busSize]; exact u.left)
  have e : (addressBus d).getD (m*n+j) root = aux (cutoff d+(m*n+j)) :=
    (conversionIndex _ _ _).right _ u.left
  rw [e,placedDigit] at b
  exact b
#print axioms startWindow
#print axioms dropIndex
#print axioms windowDrop
#print axioms windowMatch
#print axioms placedCarries
end SatReview.Gen.Hist
