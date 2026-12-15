import KnowledgeDouble
namespace SatReview.Gen.Hist.VM.Knowledge
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {c i j k : Nat} {a : Env} {es fs gs : Table}
def steps (b : Gen.Block) (xs : Signals) (i k : Nat) :=
  (terminalsLog xs (Panels.pairs b k) i).gates
theorem repeated (b : Gen.Block) (xs : Signals) (k : Nat) (h : b.rows.length = 2^b.width)
    (l : xs.length = (b.width+b.width)*k) (u : knows a es xs) (z : Known a es 0) (p : c ≤ i)
    (v : correct a (Knowledge.steps b xs i k)) :
    Span a c i (Panels.done b xs i k).next es (Knowledge.run (Knowledge.steps b xs i k) es) := by
  induction k generalizing es i xs with
  | zero => exact Span.refl _ _ _ _
  | succ k ih =>
    have e : Knowledge.steps b xs i (k+1) = Duplex.records b xs i ++
        Knowledge.steps b (Duplex.rest b xs) (Duplex.product b xs i).next k :=
      Duplex.logStep _ _ _ _
    rw [e] at v
    have w := (Knowledge.split _ _ _).mp v
    have t := double b xs h (Panels.enough l) u z p w.left
    have r : knows a es (Duplex.rest b xs) :=
      fromEvery (everyDrop (everyDrop (toEvery _ xs u) b.width) b.width)
    have y := ih _ (Panels.len l) (t.right.ext.all r) (t.right.ext.keep _ z) t.left w.right
    rw [e,Panels.cursor,Knowledge.join]
    exact t.right.join y
theorem coverage (d : Input) (o : LayoutOK d) (t : Nat) (b : Gen.Block) (k : Nat)
    (e : d.axes = Panels.pairs b k) (h : b.rows.length = 2^b.width)
    (l : d.r = (b.width+b.width)*k+1) :
    Ledger.Valid (Circuit.evaluated d t).fst (scoreEnv d t) (cutoff d) (record d).next := by
  cases addressReady d o t with
  | intro es u =>
    have len : (addressBus d).length = (b.width+b.width)*k := by rw [busSize,l]; rfl
    have eq : Signal.rest d = Knowledge.steps b (addressBus d) (converted d).next k := by
      rw [Signal.rest,e]; rfl
    have v := u.right.right.right.right
    rw [eq] at v
    have g := u.right.right.right.left
    have p : cutoff d ≤ (converted d).next := by
      rw [converted,Signal.cursor]
      exact Nat.le_add_right _ _
    have y := repeated b _ k h len u.right.right.left u.right.left.root p v
    have j : (record d).next = (Panels.done b (addressBus d) (converted d).next k).next := by
      rw [Panels.done,← e]
      rfl
    rw [u.left,eq,j]
    exact finish (Knowledge.start _ _) (g.join y)
#print axioms repeated
#print axioms coverage
end SatReview.Gen.Hist.VM.Knowledge
