import ScaleJoin
namespace SatReview.Gen.Hist.VM.Scale
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
theorem scalePrice : Forge.price scaleCode = ⟨55,2⟩ := rfl

def scaleFee := applyBudget (Forge.price scaleCode) (together Budget.size Budget.size)
def scaleMachine := timedDevice scaleCode.code scaleFee.clock
def mass (q j : Nat) (ys : List Nat) (r : Bank) :=
  (VM.pack (arena (initial q j ys r))).length

theorem within (q j : Nat) (ys : List Nat) (r : Bank) :
    let s := mass q j ys r
    Good (s+s) scaleCode (initial q j ys r) (output q j ys r) := by
  let s := mass q j ys r
  have cell (x : Bits) (h : x ∈ initial q j ys r) : x.length ≤ s :=
    Nat.le_trans (Bypass.component h) (packedTail [[],[],[],[]] _)
  have v : (Mask.table ys).length ≤ s := by
    apply cell
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have w : (Roster.ticks j).length ≤ s := by
    apply cell
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have u : j+1 ≤ s := Nat.le_trans (Nat.le_of_eq (markersLen j [false]).symm) w
  have a : s ≤ s+s := Nat.le_add_right _ _
  exact scaleOk q j ys r (Nat.le_trans v a) (Nat.le_trans (Nat.le_of_succ_le u) a)
    (Nat.add_le_add (cell _ (.head _)) (Nat.le_trans (countBound ys) v))

theorem scaleExact (q j : Nat) (ys : List Nat) (r : Bank) (coins : Bits) :
    run scaleMachine (VM.pack (arena (initial q j ys r))) coins =
      (true,VM.pack (arena (output q j ys r))) :=
  timedDeviceRun (within q j ys r).sound scaleFee.clock
    (Nat.le_trans (scaleCode.paid.covers (mass q j ys r+mass q j ys r))
      (scaleFee.covers (mass q j ys r))) coins
#print axioms scalePrice
#print axioms within
#print axioms scaleExact
end SatReview.Gen.Hist.VM.Scale
