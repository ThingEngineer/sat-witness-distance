import PanelsBounds
namespace SatReview.Gen.Hist.VM.Panels
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
structure Cover (b : Gen.Block) (xs : Signals) (i c : Nat) (g y u : Bits) (r : Bank) (s : Nat) : Prop where
  key : i ≤ g.length
  addr : (outputBits xs []).length ≤ s
  width : (Duplex.ticks b).length ≤ s
  copies : (Roster.ticks c).length ≤ s
  table : (Duplex.enc b).length ≤ s
  dim : (Duplex.dim b).length ≤ s
  src : y.length ≤ s
  rest : (VM.pack r).length ≤ s
  gates : (printed b xs i c g).length ≤ s
  terms : (written b xs i c u).length ≤ s
variable {b : Gen.Block} {xs : Signals} {i c s : Nat} {g y u : Bits} {r : Bank}
theorem enough (l : xs.length = (b.width+b.width)*(c+1)) :
    b.width+b.width ≤ xs.length := by
  rw [l,Nat.mul_succ]
  exact Nat.le_add_left _ _
theorem len (l : xs.length = (b.width+b.width)*(c+1)) :
    (Duplex.rest b xs).length = (b.width+b.width)*c := by
  have h := (Duplex.len xs _ (enough l)).right
  rw [l,Nat.mul_succ] at h
  rw [Duplex.rest,Duplex.dropTwice]
  exact Nat.le_antisymm (Duplex.cancel (Nat.le_of_eq h)) (Duplex.cancel (Nat.le_of_eq h.symm))
theorem shorter (h : Cover b xs i (c+1) g y u r s) (l : xs.length = (b.width+b.width)*(c+1)) :
    Cover b (Duplex.rest b xs) (Duplex.product b xs i).next c (edge b xs i g) y
      (out b xs i u) r s := by
  have a := (Addressing.bounds xs _ (enough l) h.addr).right.right
  rw [← Duplex.dropTwice] at a
  have t := h.gates
  have w := h.terms
  rw [printStep] at t
  rw [writeStep] at w
  exact ⟨Duplex.fresh _ _ _ _ h.key,a,h.width,Nat.le_of_succ_le h.copies,
    h.table,h.dim,h.src,h.rest,t,w⟩
#print axioms enough
#print axioms len
#print axioms shorter
end SatReview.Gen.Hist.VM.Panels
