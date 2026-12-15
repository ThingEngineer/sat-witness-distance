import ForgeGenerate
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
theorem frameFits (x : Bits) (r : Bank) :
    x.length ≤ (pack (x::r)).length ∧ (pack r).length ≤ (pack (x::r)).length := by
  rw [pack,frameLength]
  have l := Nat.mul_le_mul_right x.length (show 1 ≤ 2 by decide)
  rw [Nat.one_mul] at l
  exact ⟨Nat.le_trans l (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)),Nat.le_add_left _ _⟩

theorem packedTail (a r : Bank) : (pack r).length ≤ (pack (a++r)).length := by
  induction a with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans ih (frameFits x (xs++r)).right

theorem generous {a b : Nat} (l : a ≤ b) : a ≤ 3*b := by
  have h := Nat.mul_le_mul_right b (show 1 ≤ 3 by decide)
  rw [Nat.one_mul] at h
  exact Nat.le_trans l h

theorem headers (rs : Rows) (xs : Bus) (r : Bank) :
    let s := (pack (arena (records rs xs r))).length
    xs.length ≤ s ∧ Gen.room xs ≤ s ∧ (ownerBits xs).length ≤ s := by
  let w := arena [signs rs,[],[],[],[],[],[],[],[],[]]
  let m := markers (Gen.room xs) [false]
  have h := packedTail w (tally xs.length::ownership xs r)
  have u := frameFits (tally xs.length) (ownership xs r)
  have v := frameFits (ownerBits xs) ([]::m::r)
  have b := Nat.le_trans u.right h
  have z := Nat.le_trans (frameFits m r).left (Nat.le_trans
    (frameFits [] (m::r)).right (Nat.le_trans v.right b))
  have a := Nat.le_trans u.left h
  rw [tallyLen] at a
  have j : m.length = Gen.room xs+1 := markersLen _ _
  rw [j] at z
  exact ⟨a,Nat.le_trans (Nat.le_succ _) z,Nat.le_trans v.left b⟩
#print axioms frameFits
#print axioms packedTail
#print axioms generous
#print axioms headers
end SatReview.Gen.Hist.VM.Forge
