import UnrollRead
namespace SatReview.Gen.Hist.VM.Unroll
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem picked {d : Nat} {p : Pick} (h : p.Room d) :
    p.circuit.value.length = p.w ∧ Rebuild.positiveBus p.circuit.value := by
  have t := h.result (Nat.le_refl _)
  rw [Pick.wordEq]
  exact ⟨(revLength _ []).trans t.right,fun x hx => (readyRev t.left x hx).left⟩

variable {n L : Nat} {a : Flow.Data} {g : Bits} {f : CNF n}
theorem outSize (h : Cross.Legal a g f L) :
    (Rebuild.restored a).value.length = a.n+1 ∧
    Rebuild.positiveBus (Rebuild.restored a).value := by
  let p := Rebuild.request a
  have b := Bypass.sufficient (Rebuild.framed h) []
  have k := picked b.last
  rw [(Bypass.matchesCircuit p).right.left,Bypass.pickWidth] at k
  have e : Bypass.widthB p = a.n+1 := h.frame.exactLength
  have t : (Rebuild.tailValue a (Bypass.widthB p)).value.length = Bypass.widthB p ∧
      Rebuild.positiveBus (Rebuild.tailValue a (Bypass.widthB p)).value := k
  rw [e] at t
  exact t

theorem mapMeter (p : Constants) (w j : Nat) (m : MapData) (xs : Bus) :
    Meter (Gen.restore p w j m xs) := by
  unfold Gen.restore
  exact seqM (divideM _ _ _ _) (fun _ => seqM (lookupM _ _ _ _) (fun _ => tailM _ _ _ _ _ _))

theorem continues (h : Cross.Legal a g f L) :
    a.e+2 ≤ (Rebuild.restored a).next ∧
    (Rebuild.restored a).next ≤ (tape (Rebuild.records a) g).length := by
  have l : a.e+2 ≤ a.i := h.frame.allocated
  have t := restoreGrows (consts a.e) (a.n+1) a.j a.m a.x a.i
    (Nat.lt_of_lt_of_le (Nat.succ_pos _) l)
  exact ⟨Nat.le_trans l t,Cross.keepKeys (mapMeter _ _ _ _ _) (Rebuild.mapLog _ _ _ _ _)
    (i:=a.i) h.frame.written⟩
#print axioms picked
#print axioms outSize
#print axioms mapMeter
#print axioms continues
end SatReview.Gen.Hist.VM.Unroll
