import CascadeUpSpace
namespace SatReview.Gen.Hist.VM.Cascade
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {b : Gen.Block} {xs : Signals} {i n j D : Nat} {g s : Bits} {r : Bank}
def push (b : Gen.Block) (xs : Signals) (i : Nat) (s : Bits) :=
  stack (Duplex.side b xs i).value s
theorem next (h : Cover b xs i (n+1) j g s r D) (l : b.width*(n+1+1) ≤ xs.length) :
    Cover b (xs.drop b.width) (Duplex.side b xs i).next n (j+1) (edge b xs i g)
      (Cascade.push b xs i s) r D := by
  have e := h.gates
  rw [(step b xs i n g (enough l)).right.right] at e
  have t := Nat.le_trans (earlier _ _) e
  have u := Nat.le_trans (earlier _ _) t
  have a := (Addressing.bounds xs _ (enough l) h.addr).right.right
  have c := h.cnt
  rw [Nat.succ_add] at c
  refine ⟨Duplex.sideFresh _ _ _ _ h.key,a,h.width,c,h.table,h.dim,?_,h.tail,t⟩
  have v := bounded (fixed b xs i D g h.key u)
  rw [Cascade.push,stack,packetLen,Nat.mul_succ,Nat.add_comm (frameSize D*j)]
  exact Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left 2 v)) h.saved
def block (p : Piece) : Forge.Block := ⟨p.code,_,accounts p.clock⟩
theorem charge {p : Piece} {x y : Bank} {d : Nat} (a : Executes p x y) (h : Flow.mass x ≤ d) :
    Good d (block p) x y := ⟨Runs.grow a (monotoneClock p.clock h)⟩
theorem downPaid (h : Cover b xs i n j g s r D) {c : Nat} (l : c ≤ n) :
    Flow.mass (Duplex.entry b xs i c g (Roster.ticks j) s [] r) ≤ volume D :=
  paid _ _ _ _ _ _ _ _ _ h.addr h.width h.table h.dim h.key (Nat.le_trans (earlier _ _) h.gates)
    (Nat.le_trans l (Nat.le_trans (Nat.le_add_right _ _) h.cnt))
    (Nat.le_trans (Nat.le_add_left _ _) h.cnt) h.saved h.tail
#print axioms next
#print axioms charge
#print axioms downPaid
end SatReview.Gen.Hist.VM.Cascade
