import DividerFields
namespace SatReview.Gen.Hist.VM.Divider
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
theorem keyFits (xs : Bus) (x : Wire) (hx : x ∈ xs) :
    (digitsOf x).length ≤ (Trial.pack xs []).length := by
  induction xs with
  | nil => cases hx
  | cons _ _ ih =>
    rw [Trial.pack,packetLen]
    cases hx with
    | head =>
      have k := Nat.mul_le_mul_right (digitsOf x).length (by decide : 1 ≤ 2)
      rw [Nat.one_mul] at k
      exact Nat.le_trans k (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))
    | tail _ h => exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem large (s : Nat) : s ≤ capacity s := by
  have k := Nat.mul_le_mul_right s (by decide : 1 ≤ 2)
  rw [Nat.one_mul] at k
  exact Nat.le_trans k (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _))
    (Nat.le_succ _))

structure Framed (a : Plan) (g : Bits) : Prop where
  exactLength : a.x.length = widthD a
  signs : ∀ x, x ∈ a.x → x.pos = true
  allocated : a.e+2 ≤ a.i
  written : a.i ≤ g.length

theorem capacityOk {a : Plan} {g : Bits} (h : Framed a g) (r : Bank) :
    Suitable a (capacity (mass a g r)) := by
  have p := supplied a g r
  have k := large (mass a g r)
  have i := Nat.le_trans h.written p.left
  have w := p.right.right.left
  have u : Trial.Ready (capacity (mass a g r)) a.x := by
    intro x hx
    have f := keyFits a.x.reverse x ((reverseLists x a.x).mpr hx)
    exact ⟨h.signs x hx,Nat.le_trans f (Nat.le_trans p.right.left k)⟩
  exact ⟨u,h.exactLength,kMono (Nat.add_le_add i (Nat.mul_le_mul (Nat.mul_le_mul_left 8 w) w)),
    kMono (Nat.le_trans (Nat.le_trans h.allocated i) (Nat.le_add_right _ _)),
    Nat.le_trans p.right.right.right k,Nat.le_trans w k⟩
#print axioms keyFits
#print axioms large
#print axioms capacityOk
end SatReview.Gen.Hist.VM.Divider
