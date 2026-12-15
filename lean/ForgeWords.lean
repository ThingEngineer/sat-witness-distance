import ForgeProbe
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def binary (k : Nat) := digits k k
def signed {n : Nat} (a : Lit n) := a.sign :: binary a.idx.val

theorem binSize (k : Nat) : (binary k).length ≤ k := bitsBound (Walsh.expLarge k) _
theorem binValue (k : Nat) : Selector.val (binary k) = k := digitsVal (Nat.le_refl _)
theorem binInject {i j : Nat} (e : binary i = binary j) : i = j :=
  (binValue i).symm.trans ((congrArg Selector.val e).trans (binValue j))

variable {n d : Nat}
theorem litBound (e : n ≤ d) (a : Lit n) : (signed a).length ≤ d :=
  Nat.le_trans (Nat.succ_le_succ (binSize _)) (Nat.le_trans a.idx.isLt e)

theorem signedLaw (a b : Lit n) : signed a = signed b ↔ a = b := by
  constructor
  · intro e
    cases a with
    | mk i x =>
      cases b with
      | mk j y =>
        have z := List.cons.inj e
        have l := binInject z.right
        have t := z.left
        cases i
        cases j
        dsimp only at l t
        cases l
        cases t
        rfl
  · intro h
    cases h
    rfl

theorem litWitness (a b : Lit n) : witness (signed a) (signed b) = equalLit a b := by
  have u := Iff.trans (witnessLaw (signed a) (signed b))
    (Iff.trans (signedLaw a b) (equalLitLaw a b).symm)
  cases e : witness (signed a) (signed b) <;> cases f : equalLit a b <;>
    rw [e,f] at u
  · cases u.mpr rfl
  · cases u.mp rfl
#print axioms binSize
#print axioms binValue
#print axioms binInject
#print axioms litBound
#print axioms signedLaw
#print axioms litWitness
end SatReview.Gen.Hist.VM.Forge
