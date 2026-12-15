import ForgeOnlyStreams
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
theorem enoughBits (xs : Bus) : 1+xs.length ≤ (ownerBits xs).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [ownerBits,token,packetWord,List.length_cons,List.length_cons,frameLength]
    exact Nat.succ_le_succ (Nat.le_trans ih (Nat.le_add_left _ _))

theorem bareBounds (a e : Bits) (r : Bank) :
    let s := (pack (arena (bare a e r))).length
    a.length ≤ s ∧ e.length ≤ s := by
  let z : Bank := e::[]::[]::r
  let y : Bank := [[],[],[],[],[],[]]
  let w := arena [[],[],[],[]]
  have p := frameFits a (y++z)
  have u := packedTail w (a::(y++z))
  have l := Nat.le_trans (frameFits e ([]::[]::r)).left (packedTail y z)
  exact ⟨Nat.le_trans p.left u,Nat.le_trans l (Nat.le_trans p.right u)⟩

theorem streamSize (x : Input) (r : Bank) :
    let s := (pack (arena (streams x r))).length
    3*(owners x).length ≤ 3*s ∧ keyLimit (owners x).length ≤ 3*s ∧
      (ownerBits (owners x)).length ≤ 3*s ∧ (signs (record x).rows).length ≤ 3*s := by
  have h := bareBounds (signs (record x).rows) (ownerBits (owners x)) r
  have u := Nat.le_trans (enoughBits _) h.right
  exact ⟨Nat.mul_le_mul_left 3 (Nat.le_trans (Nat.le_add_left _ _) u),
    Nat.mul_le_mul (show 2 ≤ 3 by decide) u,generous h.right,generous h.left⟩
#print axioms enoughBits
#print axioms bareBounds
#print axioms streamSize
end SatReview.Gen.Hist.VM.Forge
