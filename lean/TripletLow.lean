import CharacterTable
namespace SatReview.Gen.Hist.VM.Triplet
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def sum (k a b c : Nat) := Walsh.joinCode k a (Walsh.joinCode k b c)
def xor (a b : Bool) := !(a == b)
theorem lowJoin (k a b : Nat) :
    digit (Walsh.joinCode (k+1) a b) 0 = Triplet.xor (digit a 0) (digit b 0) := by
  have h (n : Nat) : digit n 0 = (n%2 == 1) := rfl
  rw [h,(Walsh.joinSplit _ _ _).right]
  cases Character.low a with
  | inl v => cases Character.low b with
    | inl w => rw [v.left,v.right,w.left,w.right]; rfl
    | inr w => rw [v.left,v.right,w.left,w.right]; rfl
  | inr v => cases Character.low b with
    | inl w => rw [v.left,v.right,w.left,w.right]; rfl
    | inr w => rw [v.left,v.right,w.left,w.right]; rfl
def matchesBit (t a b c : Bool) := t == Triplet.xor a (Triplet.xor b c)
def eqWord (k t a b c : Nat) :=
  Direct.word k t = Direct.word k (Triplet.sum k a b c)
theorem eqStep (k t a b c : Nat) :
    eqWord (k+1) t a b c ↔
      matchesBit (digit t 0) (digit a 0) (digit b 0) (digit c 0) = true ∧
        eqWord k (t/2) (a/2) (b/2) (c/2) := by
  have h : Triplet.sum (k+1) a b c /2 = Triplet.sum k (a/2) (b/2) (c/2) := by
    rw [Triplet.sum,(Walsh.joinSplit _ _ _).left,(Walsh.joinSplit _ _ _).left]
    rfl
  have u (x y : Bool) (p q : Bits) :
      (x::p = y::q) ↔ ((x == y) = true ∧ p = q) := by
    constructor
    · intro e
      cases e
      cases x <;> exact ⟨rfl,rfl⟩
    · intro e
      rw [e.right]
      cases x <;> cases y <;> first | rfl | cases e.left
  unfold eqWord
  rw [Character.wordStep,Character.wordStep,h,Triplet.sum,lowJoin,lowJoin]
  exact u _ _ _ _
#print axioms lowJoin
#print axioms eqStep
end SatReview.Gen.Hist.VM.Triplet
