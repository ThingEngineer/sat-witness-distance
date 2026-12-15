import TapeMachine
namespace SatReview.Gen.Hist.VM
open Names
def saved (s : Config) (r : Bank) : Config := ⟨s.pc,s.data++r⟩

theorem catLaw {α : Type} (x y z : List α) : (x++y)++z = x++(y++z) := by
  induction x with
  | nil => rfl
  | cons a x ih => exact congrArg (List.cons a) ih

variable {P : Listing} {s u : Config} {n t : Nat} {f : Event}
theorem savedStep (r : Bank) (h : Step P s u) : Step P (saved s r) (saved u r) := by
  cases h with
  | put xs x ys a =>
    unfold saved
    dsimp only
    rw [catLaw,catLaw]
    exact Step.put xs x (ys++r) a
  | take xs x ys a =>
    unfold saved
    dsimp only
    rw [catLaw,catLaw]
    exact Step.take xs x (ys++r) a

theorem savedRoute (r : Bank) (h : Route P s n u) :
    Route P (saved s r) n (saved u r) := by
  induction h with
  | stay => exact Route.stay _
  | one a => exact Route.one (savedStep r a)
  | join _ _ a b => exact a.join b
  | weaken _ e ih => exact ih.weaken e

theorem savedSolves (r : Bank) (h : Solves P s n t f) :
    Solves P (saved s r) n t f := by
  induction h with
  | halt a e => exact Solves.halt a e
  | lead a _ ih => exact Solves.lead (savedRoute r a) ih
  | branch a _ ih => exact Solves.branch a ih
  | weaken _ e ih => exact ih.weaken e

def checkBit (x w : Bits) := (run satVerifier (paired x w) []).fst

theorem checkBitIff (x w : Bits) : checkBit x w = true ↔ verifies x w :=
  satVerifierLaw x w []

theorem judgeRun (x w : Bits) :
    Solves satCode (declareState 11 w x []) (allowance x 7) 0 (fun _ => checkBit x w) := by
  cases satParse w x with
  | intro v z =>
    apply z.left.congr
    intro _ _
    have h := z.right.trans (checkBitIff x w).symm
    cases v with
    | true => exact (h.mp rfl).symm
    | false =>
      cases e : checkBit x w with
      | false => rfl
      | true => cases h.mpr e
#print axioms catLaw
#print axioms savedStep
#print axioms savedRoute
#print axioms savedSolves
#print axioms checkBitIff
#print axioms judgeRun
end SatReview.Gen.Hist.VM
