import Halving
namespace SatReview.Gen.Hist
open Names
-- Query words are finite and the rule sees only the current input and word.
abbrev Answers := (d : Input) → Word (owners d).length
abbrev Rule := (d : Input) → Word (owners d).length → MapData × Nat
def advance (p : Rule) (a : Answers) (d : Input) :=
  let changeSet := p d (a d)
  update d changeSet.fst changeSet.snd

def threshold (d : Input) := 2^d.r + 2^d.r
def drive (p : Rule) (a : Answers) : Nat → Input → Input
  | 0,d => d
  | fuel+1,d =>
    if threshold d ≤ d.limit then drive p a fuel (advance p a d) else d

-- Reach uses no correctness or progress hypothesis.
inductive Reach (p : Rule) (a : Answers) (base : Input) : Input → Prop where
  | init : Reach p a base base
  | next {d : Input} : Reach p a base d → threshold d ≤ d.limit →
      Reach p a base (advance p a d)

def Fast (B : Nat) (p : Rule) (a : Answers) (base : Input) :=
  ∀ d, Reach p a base d → threshold d ≤ d.limit →
    Pace B d.r (p d (a d)).fst (p d (a d)).snd d.limit

def Safe (p : Rule) (a : Answers) (base : Input) :=
  ∀ d, Reach p a base d → threshold d ≤ d.limit →
    ∃ slack, justified d (a d) (p d (a d)).fst slack ∧
      (Has (formula d) → Explains d (a d) slack)

variable {p : Rule} {a : Answers} {base d : Input} {B : Nat}
theorem driven (h : Reach p a base d) (fuel : Nat) :
    Reach p a base (drive p a fuel d) := by
  induction fuel generalizing d with
  | zero => exact h
  | succ k ih =>
    rw [drive]
    cases Nat.lt_or_ge d.limit (threshold d) with
    | inl lt => rw [if_neg (Nat.not_le_of_gt lt)]; exact h
    | inr ge => rw [if_pos ge]; exact ih (Reach.next h ge)

theorem driveStats (speed : Fast B p a base) (h : Reach p a base d) (fuel : Nat) :
    ∃ k, Descent (B+B) k d.limit (drive p a fuel d).limit ∧
      (drive p a fuel d).maps.length = d.maps.length + k ∧
      (drive p a fuel d).r = d.r ∧
      ((drive p a fuel d).limit < threshold d ∨ k = fuel) := by
  induction fuel generalizing d with
  | zero => exact ⟨0,Descent.nil _,rfl,rfl,Or.inr rfl⟩
  | succ k ih =>
    rw [drive]
    cases Nat.lt_or_ge d.limit (threshold d) with
    | inl lt =>
      rw [if_neg (Nat.not_le_of_gt lt)]
      exact ⟨0,Descent.nil _,rfl,rfl,Or.inl lt⟩
    | inr ge =>
      rw [if_pos ge]
      have f := speed d h ge
      cases ih (Reach.next h ge) with
      | intro j hj =>
        refine ⟨j+1,Descent.more (budgetDrop f) (twoLeft f) hj.left,?_,hj.right.right.left,?_⟩
        · rw [hj.right.left]
          exact Nat.succ_add d.maps.length j
        · cases hj.right.right.right with
          | inl lt => exact Or.inl lt
          | inr eq => exact Or.inr (congrArg Nat.succ eq)

theorem driveTrace (speed : Fast B p a base) (safe : Safe p a base)
    (h : Reach p a base d) (fuel : Nat) : Trace d (drive p a fuel d) := by
  induction fuel generalizing d with
  | zero => exact Trace.stop d
  | succ k ih =>
    rw [drive]
    cases Nat.lt_or_ge d.limit (threshold d) with
    | inl lt =>
      rw [if_neg (Nat.not_le_of_gt lt)]
      exact Trace.stop d
    | inr ge =>
      rw [if_pos ge]
      cases safe d h ge with
      | intro slack hs =>
        exact Trace.round (speed d h ge).step (a d) hs.left hs.right (ih (Reach.next h ge))

#print axioms driven
#print axioms driveStats
#print axioms driveTrace
end SatReview.Gen.Hist
