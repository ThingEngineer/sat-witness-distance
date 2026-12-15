import QueryTrie
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
variable {n : Nat}
def Indexes (t : Trie n) (g : CNF n) :=
  ∀ b, ∀ c, c ∈ bucket b t ↔ c ∈ g ∧ path c = b

theorem noEntries : Indexes (.empty : Trie n) [] := by
  intro b c
  rw [vacant]
  exact ⟨fun h => False.elim (by cases h),fun h => h.left⟩

theorem added {t : Trie n} {g : CNF n} (h : Indexes t g) (a : Clause n) :
    Indexes (insert a (path a) t) (a::g) := by
  intro b c
  cases decEq b (path a) with
  | isTrue e =>
    rw [e,atKey]
    constructor
    · intro l
      cases l with
      | head => exact ⟨List.Mem.head _,rfl⟩
      | tail _ p =>
        have v := (h _ _).mp p
        exact ⟨List.Mem.tail _ v.left,v.right⟩
    · intro l
      cases l.left with
      | head => exact List.Mem.head _
      | tail _ p => exact List.Mem.tail _ ((h _ _).mpr ⟨p,l.right⟩)
  | isFalse e =>
    rw [offKey _ _ _ _ e]
    apply Iff.trans (h b c)
    constructor
    · intro l; exact ⟨List.Mem.tail _ l.left,l.right⟩
    · intro l
      cases l.left with
      | head => exact False.elim (e l.right.symm)
      | tail _ p => exact ⟨p,l.right⟩

theorem queryLaw {t : Trie n} {g : CNF n} (h : Indexes t g) (a : Clause n) :
    duplicateOf a (bucket (path a) t) = duplicateOf a g := by
  have e : duplicateOf a (bucket (path a) t) = true ↔ duplicateOf a g = true := by
    apply Iff.trans (duplicateLaw _ _)
    apply Iff.trans _ (duplicateLaw _ _).symm
    constructor
    · intro x
      cases x with
      | intro c l => exact ⟨c,((h _ c).mp l.left).left,l.right⟩
    · intro x
      cases x with
      | intro c l =>
        have u : path c = path a := by unfold path; rw [topSame l.right]
        exact ⟨c,(h _ c).mpr ⟨l.left,u⟩,l.right⟩
  cases x : duplicateOf a (bucket (path a) t) <;> cases y : duplicateOf a g
  · rfl
  · have z := e.mpr y; rw [x] at z; cases z
  · have z := e.mp x; rw [y] at z; cases z
  · rfl
#print axioms noEntries
#print axioms added
#print axioms queryLaw
end SatReview.Gen.Hist.VM.Query
