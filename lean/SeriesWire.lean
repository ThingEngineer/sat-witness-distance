import SeriesInvariant
namespace SatReview.Gen.Hist.VM.Series
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem born (p : Pick) (j : Nat) : Trial.Ready (K (p.keyAt j)) (p.D j) := by
  induction j with
  | zero => exact emptyReady _
  | succ j ih =>
    rw [Pick.fresh,Pick.diffEq]
    apply readyCons (plainFits (Start.earlier (Nat.le_refl _)))
    intro x hx
    have b := ih x hx
    exact ⟨b.left,Nat.le_trans b.right (kMono (Nat.le_add_right _ 3))⟩

theorem pickedKeys (p : Pick) : Trial.Ready (K p.circuit.next) p.circuit.value := by
  rw [Pick.indexEq,Pick.wordEq]
  exact readyRev (born p _)

theorem outputKeys {n L : Nat} {a : Flow.Data} {g : Bits} {f : CNF n}
    (h : Cross.Legal a g f L) :
    Trial.Ready (K (Rebuild.restored a).next) (Rebuild.restored a).value := by
  let p := Rebuild.request a
  have b := pickedKeys (Bypass.pick p)
  have e := Bypass.matchesCircuit p
  rw [e.left,e.right.left] at b
  have t : Trial.Ready (K (Rebuild.tailValue a (Bypass.widthB p)).next)
      (Rebuild.tailValue a (Bypass.widthB p)).value := b
  have w : Bypass.widthB p = a.n+1 := h.frame.exactLength
  rw [w] at t
  exact t
#print axioms born
#print axioms pickedKeys
#print axioms outputKeys
end SatReview.Gen.Hist.VM.Series
