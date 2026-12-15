import TapeTMLift
namespace SatReview.Gen.Hist.VM.TapeTM
open Names Iso Aff
def acceptsTM (m : Machine) (x b : Bits) := (result m x b).fst = true
def poly (L : Language) := ∃ m, ∀ x, L x ↔ acceptsTM m x []
def verifier (L : Language) := ∃ (m : Machine) (c : Clock), ∀ x, L x ↔
  ∃ w : Bits, w.length ≤ c.bound x.length ∧ acceptsTM m (unary x.length (x++w)) []
def random (L : Language) := ∃ m : Machine, ∀ x,
  (L x → AtLeast 1 2 (m.clock.bound x.length) (acceptsTM m x)) ∧
  (∀ b : Bits, b.length = m.clock.bound x.length → acceptsTM m x b → L x)

theorem acceptIff (m : Program) (x b : Bits) :
    acceptsTM (translate m) x b ↔ accepts m x (thin b) := by
  unfold acceptsTM accepts
  rw [exactRun]
  exact Iff.rfl

variable {L : Language}
theorem toP (h : InP L) : poly L := by
  cases h with
  | intro m w => exact ⟨translate m,fun x => (w x).trans (acceptIff m x []).symm⟩
theorem toNP (h : InNP L) : verifier L := by
  cases h with
  | intro m h =>
    cases h with
    | intro c a =>
      refine ⟨translate m,c,?_⟩
      intro x
      apply Iff.trans (a x)
      constructor
      · intro e
        cases e with
        | intro w z => exact ⟨w,z.left,(acceptIff _ _ _).mpr z.right⟩
      · intro e
        cases e with
        | intro w z => exact ⟨w,z.left,(acceptIff _ _ _).mp z.right⟩

theorem toRP (h : InRP L) : random L := by
  cases h with
  | intro m w =>
    refine ⟨translate m,?_⟩
    intro x
    rw [budget]
    constructor
    · intro a
      exact probabilityTransfer 1 2 _ _ _ (fun b _ => (acceptIff m x b).symm)
        (atLeast _ ((w x).left a))
    · intro b l e
      exact (w x).right _ (lengthThin _ _ l) ((acceptIff _ _ _).mp e)
#print axioms acceptIff
#print axioms toP
#print axioms toNP
#print axioms toRP
end SatReview.Gen.Hist.VM.TapeTM
