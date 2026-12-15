import TailOwner
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {p k : Nat}

structure PackedPairs (d : Input) (p : Nat) : Prop where
  layout : LayoutOK d
  widths : equalWidths p d.axes
  filled : needs d.axes = d.r-1
  nonempty : 0 < d.axes.length

theorem packedBits (a : PackedPairs d p) : p*d.axes.length = d.r-1 :=
  (totalBits a.widths).symm.trans a.filled

theorem packedVolume (a : PackedPairs d p) : (2^p)^d.axes.length = 2^(d.r-1) := by
  rw [powerRepeat,packedBits a]

theorem convertedOwner (a : PackedPairs d p) (lo : cutoff d ≤ k)
    (hi : k < (converted d).next) :
    ∃ j, j < d.axes.length ∧ readsOnly d p j k := by
  cases Nat.le.dest lo with
  | intro r e =>
    rw [busStart,← e] at hi
    have v := Rank.cancelLt hi
    have q := v
    rw [← packedBits a] at q
    have g : 0 < p := by
      cases Nat.eq_zero_or_pos p with
      | inr h => exact h
      | inl h => rw [h,Nat.zero_mul] at q; exact False.elim (Nat.not_lt_zero _ q)
    refine ⟨r/p,earlyQuot g q,?_⟩
    intro t u h
    have z := h (r%p) (Nat.mod_lt _ g)
    rw [Nat.add_comm,qrDecomp] at z
    rw [← e,evenConverted a.layout _ _ v,evenConverted a.layout _ _ v,z]

theorem scoredOwner (a : PackedPairs d p) (lo : cutoff d ≤ k)
    (hi : k < (record d).next) : ∃ j, j < d.axes.length ∧ readsOnly d p j k := by
  cases Nat.lt_or_ge k (converted d).next with
  | inl l => exact convertedOwner a lo l
  | inr l =>
    rw [(recordSplit d).right.left] at hi
    cases tailOwner a.layout (initialTail a.layout a.widths) l hi with
    | intro j h =>
      have v := h.right
      rw [Nat.zero_add] at v
      exact ⟨j,v⟩

theorem localOwner (a : PackedPairs d p) (z : Word (owners d).length)
    (hi : k < (record d).next) : oneChunk p d.axes.length (chargeAt d z k) := by
  have h (t u : Nat) (r : cutoff d ≤ k → evenScore d t k = evenScore d u k) :
      chargeAt d z k t = chargeAt d z k u :=
    sameCost z ((evenRoot a.layout t).trans (evenRoot a.layout u).symm) r
  cases Nat.lt_or_ge k (cutoff d) with
  | inl l => exact ⟨0,a.nonempty,fun t u _ => h t u (fun e => False.elim (Nat.not_le_of_gt l e))⟩
  | inr l =>
    cases scoredOwner a l hi with
    | intro j g => exact ⟨j,g.left,fun t u e => h t u (fun _ => g.right t u e)⟩
#print axioms packedBits
#print axioms packedVolume
#print axioms convertedOwner
#print axioms scoredOwner
#print axioms localOwner
end SatReview.Gen.Hist
