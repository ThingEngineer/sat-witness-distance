import CrossKeys
namespace SatReview.Gen.Hist.VM.Cross
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
open Grove Canopy Mask Roster Socket
def search (L : Nat) : Piece := ⟨lookupCode.code,(lookupFee L).clock⟩
theorem searchOk {i j L : Nat} (p : Constants) (g : Bits) (pos : 0 < i)
    (hi : i ≤ g.length) (ys : List Nat) (len : ys.length ≤ 2^j)
    (addr : Bus) (h : ∀ x, x ∈ addr → x.pos = true) (width : j ≤ addr.length)
    (r : Bank) (bound : 2^j ≤ Canopy.period L (Flow.mass (beforeLookup g i j ys addr r))) :
    Executes (search L) (beforeLookup g i j ys addr r) (afterLookup p g i j ys addr r) := by
  let x := beforeLookup g i j ys addr r
  let s := Flow.mass x
  let P := Canopy.period L s
  let d := Socket.allowance s P
  have y : (Mask.table ys).length ≤ s := by
    apply Flow.field
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have e : (Trial.pack addr []).length ≤ s := by
    apply Flow.field
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have z : i ≤ s := Nat.le_trans hi (Flow.field (.head _))
  have u := Roster.room bound z y len (Nat.le_refl _)
  have k := enough u bound
  have t := Roster.room bound z y len (Nat.le_add_right _ (2*P))
  have hr := Bypass.signsReady h (Nat.le_trans e (coversSize s P))
  have w := selectionReady p addr pos hr width k (Nat.le_of_succ_le t.start.height)
  have cert := lookupOk p addr t w g r
  exact cert.sound.grow (Nat.le_trans (lookupCode.paid.covers d) ((lookupFee L).covers s))
#print axioms searchOk
end SatReview.Gen.Hist.VM.Cross
