import DirectProgram
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
theorem wordVal (n i : Nat) (l : i < 2^n) : val (word n i) = i := by
  let w := word n i
  have len : w.length = n := serializeLength _ _
  have a := canonical w
  rw [len] at a
  apply digitsInject _ _ n
  · intro j h
    have v : readBit (word n (val w)) j = digit (val w) j := serializeRead _ _ _ h
    rw [a] at v
    exact v.symm.trans (serializeRead n (asBit i) j h)
  · have u := valUpper w
    rw [len] at u
    rw [shiftSmall _ _ u,shiftSmall _ _ l]

-- The following invariant is independent of the existing scan definition.
def Best (y : Bits) (n t : Nat) : Reply → Prop
  | .miss _ => ∀ w : Bits, w.length = n → val w < t → ¬ verifies y w
  | .hit w => w.length = n ∧ val w < t ∧ verifies y w ∧
      ∀ z : Bits, z.length = n → val z < t → verifies y z → val z ≤ val w

theorem maximum (y b : Bits) (n t : Nat) (h : t ≤ 2^n) : Best y n t (hunt y n b t) := by
  induction t with
  | zero => exact fun _ _ v => False.elim (Nat.not_lt_zero _ v)
  | succ i ih =>
    rw [hunt]
    cases e : test y (word n i) with
    | true =>
      rw [if_pos rfl,Best]
      exact ⟨serializeLength _ _,(wordVal _ _ h).symm ▸ Nat.lt_succ_self i,
        (satVerifierLaw _ _ []).mp e,fun z _ l _ =>
          Nat.le_trans (Nat.le_of_lt_succ l) (Nat.le_of_eq (wordVal n i h).symm)⟩
    | false =>
      rw [if_neg (by decide)]
      have step (z : Bits) (l : z.length = n) (a : val z < i+1) (u : verifies y z) :
          val z < i := by
        cases Nat.lt_or_ge (val z) i with
        | inl r => exact r
        | inr r =>
          have p := Nat.le_antisymm (Nat.le_of_lt_succ a) r
          have q := canonical z
          rw [l,p] at q
          have v : test y z = true := (satVerifierLaw y z []).mpr u
          rw [q,v] at e
          cases e
      have g := ih (Nat.le_trans (Nat.le_succ _) h)
      cases r : hunt y n b i <;> rw [r,Best] at g
      · exact ⟨g.left,Nat.lt_trans g.right.left (Nat.lt_succ_self _),g.right.right.left,
          fun z l a u => g.right.right.right z l (step z l a u) u⟩
      · exact fun z l a u => g z l (step z l a u) u
#print axioms wordVal
#print axioms maximum
end SatReview.Gen.Hist.VM.Direct
