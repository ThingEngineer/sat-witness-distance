import ClausesBatch
namespace SatReview.Gen.Hist.VM.Clauses
open Names Iso SatReview.Gen.Hist.VM.Tableau
def letters (f : Letter → Rows) := f none ++ (f (some false) ++ f (some true))
def both (f : Bool → Rows) := f false ++ f true

variable (m : Marks)
theorem eachLetter (f : Letter → Rows) :
    allRows m (letters f) ↔ ∀ a, allRows m (f a) := by
  apply Iff.trans (cat m _ _)
  constructor
  · intro h a
    have u := (cat m _ _).mp h.right
    cases a with
    | none => exact h.left
    | some v => cases v with
      | false => exact u.left
      | true => exact u.right
  intro h
  exact ⟨h _,(cat m _ _).mpr ⟨h _,h _⟩⟩

theorem eachSide (f : Bool → Rows) :
    allRows m (both f) ↔ ∀ a, allRows m (f a) := by
  apply Iff.trans (cat m _ _)
  constructor
  · intro h a
    cases a with
    | false => exact h.left
    | true => exact h.right
  intro h
  exact ⟨h _,h _⟩

def jump (c : Code) (t i : Nat) := letters (fun a =>
  [.fire (.ctrl t i) (.cell t (Tableau.port (c.get? i)) 0 a) (.ctrl (t+1) (target c i a (c.get? i)))])
theorem jumpOk (c : Code) (t i : Nat) :
    allRows m (jump c t i) ↔ ∀ a, m.ctrl t i → m.tape t (Tableau.port (c.get? i)) 0 a →
    m.ctrl (t+1) (target c i a (c.get? i)) := by
  unfold jump
  apply Iff.trans (eachLetter _ _)
  exact ⟨fun h a => (h a).left,fun h a => ⟨h a,True.intro⟩⟩

def move (t i : Nat) (d : Bool) (k : Nat) : Feed → Rows
  | .literal v => [.imply (.ctrl t i) (.cell (t+1) d k (some v))]
  | .read j => letters (fun a =>
      [.fire (.ctrl t i) (.cell t d j a) (.cell (t+1) d k a)])

theorem moveOk (t i : Nat) (d : Bool) (k : Nat) (f : Feed) :
    allRows m (move t i d k f) ↔ ∀ a, m.ctrl t i → premise (m.tape t d) a f →
    m.tape (t+1) d k a := by
  cases f with
  | literal v =>
    constructor
    · intro h a l e
      rw [← (show some v = a from e)]
      exact h.left l
    intro h
    exact ⟨fun u => h (some v) u rfl,True.intro⟩
  | read j =>
    rw [move]
    apply Iff.trans (eachLetter _ _)
    exact ⟨fun h a => (h a).left,fun h a => ⟨h a,True.intro⟩⟩
#print axioms eachLetter
#print axioms eachSide
#print axioms jumpOk
#print axioms moveOk
end SatReview.Gen.Hist.VM.Clauses
