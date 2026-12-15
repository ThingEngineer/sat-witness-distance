import Dimension
namespace SatReview.Gen.Hist.Walsh
open Names
-- Empty assignments and the two positive-arity branches use one interface.
def emptyResult (g : CNF 0) : Option (Word 0) :=
  if eval (fun _ => false) g then some (restrict 0 (fun _ => false)) else none

theorem emptyResultSound (g : CNF 0) (v : Word 0) (h : emptyResult g = some v) : Sat g v := by
  unfold emptyResult at h
  cases decEq (eval (fun _ => false) g) true with
  | isTrue yes =>
    rw [if_pos yes] at h
    cases h
    exact (finiteSat g _).mpr yes
  | isFalse no => rw [if_neg no] at h; cases h

theorem emptyResultComplete (g : CNF 0) (h : Has g) : ∃ v, emptyResult g = some v := by
  cases h with
  | intro w hw =>
    have e := onlyDeclared g (extend 0 w) (fun _ => false)
      (fun i l => False.elim (Nat.not_lt_zero i l)) hw
    unfold emptyResult
    unfold Accept at e
    rw [if_pos e]
    exact ⟨_,rfl⟩

def uniformCoins (q : Chance) (m : Program) : (n : Nat) → CNF n → Nat
  | 0,_ => 0
  | n+1,g => recoveryCoins q m g (dimension (n+1) g.length) (sideLength q)

def uniformWitness (q : Chance) (m : Program) :
    (n : Nat) → CNF n → Bits → Option (Word n)
  | 0,g => fun _ => emptyResult g
  | n+1,g => recover q m g (dimension (n+1) g.length) (sideLength q)

theorem uniformRecovery {q : Chance} (h : Randomized (uniqueOn restricted3) q) :
    ∃ m, uniqueCorrect m q ∧ ∀ n (g : CNF n),
      (∀ b v, uniformWitness q m n g b = some v → Sat g v) ∧
      (Width g → Unique g → AtLeast 15 16 (uniformCoins q m n g)
        (fun b => ∃ v, uniformWitness q m n g b = some v)) := by
  cases addressRecovery h with
  | intro m hm =>
    refine ⟨m,hm.left,?_⟩
    intro n g
    cases n with
    | zero =>
      refine ⟨fun _ v => emptyResultSound g v,?_⟩
      intro _ u
      cases u with
      | intro w hw =>
        exact ⟨1,Or.inl ⟨emptyResultComplete g ⟨w,hw.left⟩,rfl⟩,(by decide : 15 * tapes 0 ≤ 16 * 1)⟩
    | succ n =>
      have a := hm.right n g (dimension (n+1) g.length) (sideLength q)
      exact ⟨a.left,fun wf => a.right.right wf (dimensionPositive _ _) (sidePositive q)
        (Nat.le_refl _) automaticError⟩
#print axioms emptyResultSound
#print axioms emptyResultComplete
#print axioms uniformRecovery
end SatReview.Gen.Hist.Walsh
