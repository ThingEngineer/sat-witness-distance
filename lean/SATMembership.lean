import SATClock
namespace SatReview.Gen.Hist.VM
open Names
def serialize : Nat → (Nat → Bool) → Bits
  | 0,_ => []
  | n+1,a => a 0 :: serialize n (fun i => a (i+1))

theorem serializeLength (n : Nat) (a : Nat → Bool) : (serialize n a).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih _)

theorem serializeRead (n : Nat) (a : Nat → Bool) (i : Nat) (h : i < n) :
    readBit (serialize n a) i = a i := by
  induction n generalizing a i with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (fun j => a (j+1)) i (Nat.lt_of_succ_lt_succ h)

theorem onFormula {n : Nat} (g : CNF n) (w b : Bits) (e : w.length = n) :
    accepts satVerifier (paired (putCNF g []) w) b ↔ Width g ∧ Accept g (readBit w) := by
  cases e
  apply Iff.trans (satVerifierLaw _ _ _)
  apply Iff.trans (verifiesIff _ _)
  constructor
  · intro h
    cases h with
    | intro f u =>
      rw [(formulaDelimited g f _ _ u.left).left]
      exact u.right
  · exact fun h => ⟨g,rfl,h⟩

theorem onAssignment {n : Nat} (g : CNF n) (z : Word n) (b : Bits) :
    accepts satVerifier (paired (putCNF g []) (serialize n (extend n z))) b ↔ Width g ∧ Sat g z := by
  apply Iff.trans (onFormula g _ b (serializeLength n _))
  unfold Sat Accept
  rw [formulaLocal g _ (extend n z) (serializeRead n _)]
  exact Iff.rfl

theorem satInNP : InNP satLanguage := by
  refine ⟨satVerifier,Iso.Budget.size.clock,?_⟩
  intro x
  constructor
  · intro h
    cases h with
    | intro n u =>
      cases u with
      | intro g v =>
        cases v.right.right with
        | intro z s =>
          rw [v.left]
          refine ⟨serialize n (extend n z),?_,(onAssignment g z []).mpr ⟨v.right.left,s⟩⟩
          rw [serializeLength]
          exact Nat.le_trans (declaredBound g []) (Iso.Budget.size.covers _)
  · intro h
    cases h with
    | intro w v => exact verifierSound _ _ _ v.right
#print axioms serializeLength
#print axioms serializeRead
#print axioms onFormula
#print axioms onAssignment
#print axioms satInNP
end SatReview.Gen.Hist.VM
