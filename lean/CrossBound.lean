import CrossRun
namespace SatReview.Gen.Hist.VM.Cross
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
structure Legal {n : Nat} (a : Flow.Data) (g : Bits) (f : CNF n) (L : Nat) : Prop where
  frame : Divider.Framed (plan a) g
  height : a.j ≤ Canopy.height f L
  len : a.m.kept.length ≤ 2^a.j
  width : a.j ≤ a.n+1

variable {n L : Nat} {a : Flow.Data} {g : Bits} {f : CNF n}
theorem periodBound (h : Legal a g f L) (r : Bank) :
    2^a.j ≤ Canopy.period L (Flow.mass (Flow.prepared a g (Roster.ticks a.j::putCNF f []::r))) := by
  have b : (putCNF f []).length ≤ Flow.mass (Flow.prepared a g (Roster.ticks a.j::putCNF f []::r)) := by
    apply Flow.field
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))
  exact Nat.le_trans (Nat.pow_le_pow_of_le_right (by decide : 0 < 2) h.height) (Canopy.heightCap f L b)

def answer (a : Flow.Data) (g : Bits) (r : Bank) :=
  Socket.afterLookup (consts a.e) (written a g) (divided a).next a.j a.m.kept
    (divided a).value.snd (reserved a r)
theorem findOk (h : Legal a g f L) (r : Bank) :
    Executes (search L) (Flow.prepared a g (Roster.ticks a.j::putCNF f []::r)) (answer a g (Roster.ticks a.j::putCNF f []::r)) := by
  let p := plan a
  have u := Divider.stable (Divider.capacityOk h.frame r) (Divider.widthD p) (Nat.le_refl _)
  have l : 0 < p.i := Nat.lt_of_lt_of_le (Nat.succ_pos _) h.frame.allocated
  have pos : 0 < (divided a).next := Nat.lt_of_lt_of_le l
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq u.fresh.symm))
  exact searchOk (consts a.e) (written a g) pos (writtenBound h.frame) a.m.kept h.len
    (divided a).value.snd (fun x hx => (u.remainder x hx).left)
    (Nat.le_trans h.width (Nat.le_of_eq u.length.symm)) (reserved a (Roster.ticks a.j::putCNF f []::r))
    (periodBound h r)
#print axioms periodBound
#print axioms findOk
end SatReview.Gen.Hist.VM.Cross
