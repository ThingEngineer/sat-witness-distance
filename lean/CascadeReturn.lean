import CascadeNext
namespace SatReview.Gen.Hist.VM.Cascade
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {b : Gen.Block} {xs : Signals} {i n j D : Nat} {g s : Bits} {r : Bank}
def endAt (b : Gen.Block) (xs : Signals) (i n j : Nat) (g s : Bits) (r : Bank) :=
  let v := value b xs i n
  top v.value v.next (Cascade.print b xs i n g) (Roster.ticks j) s (trail b (rest b xs n) r)
theorem unwind (h : Cover b xs i (n+1) j g s r D) (l : b.width*(n+1+1) ≤ xs.length) :
    let v := Duplex.side b xs i
    Forge.Walk (volume D) 12 (block Cascade.up) 1
      (endAt b (xs.drop b.width) v.next n (j+1) (edge b xs i g) (Cascade.push b xs i s) r)
      (endAt b xs i (n+1) j g s r) := by
  let v := Duplex.side b xs i
  let z := xs.drop b.width
  let u := value b z v.next n
  let g1 := edge b xs i g
  let g2 := Cascade.print b z v.next n g1
  let y := rest b z n
  let t := trail b y r
  let s1 := Cascade.push b xs i s
  have a := Cascade.next h l
  have k := Cascade.done b z v.next n D g1 a.key (fewer l) a.gates
  have d := (Addressing.bounds z _ (fewer l) a.addr).right.right
  have m := Nat.le_trans (Nat.le_add_left _ _) a.cnt
  have e := paidUp u.value b y u.next j D g2 s1 r d h.width h.table h.dim
    (fresh b z v.next n g1 a.key) a.gates k.left (Nat.le_of_succ_le m)
    (Nat.le_trans a.saved (Nat.mul_le_mul_left _ m)) h.tail
  have w := Cascade.charge (upOk v.value u.value u.next g2 (Roster.ticks j) s t
    (Duplex.sideSigned _ _ _) k.right (fresh _ _ _ _ _ a.key)) e
  have f := step b xs i n g (enough l)
  dsimp only at f
  dsimp only [endAt]
  rw [f.left,f.right.left,f.right.right,restStep]
  exact once [g2,Signal.digit u.next,[],[],[false],[],outputBits u.value [],[],[],[],[],[]]
    (Roster.ticks j) (s1::t) w
#print axioms unwind
end SatReview.Gen.Hist.VM.Cascade
