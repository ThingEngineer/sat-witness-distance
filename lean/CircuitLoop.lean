import CircuitGrowth
namespace SatReview.Gen.Hist.VM.Circuit
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem timeBound (gs : Gates) : Circuit.time gs ≤ (Forward.forward gs [false]).length := by
  induction gs with
  | nil => exact Nat.zero_le _
  | cons a gs ih => exact Nat.le_trans (Nat.add_le_add_left ih _) (tickCost a _)
def front (es : Entries) : Bank := [[],[],[],[],[],[],Ledger.tape es]
def endState (t : Entries × Bits) (r : Bank) := desk t.fst [] t.snd r
theorem walk {d : Nat} (gs : Gates) (es : Entries) (b : Bits) (r : Bank)
    (h : (Ledger.tape es).length + (Forward.forward gs [false]).length ≤ d) :
    Forge.Walk d 7 Circuit.step (Circuit.time gs) (desk es (Forward.forward gs [false]) b r)
      (desk (evaluate gs es b).fst [false] (evaluate gs es b).snd r) := by
  induction gs generalizing es b with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons a gs ih =>
    have v := fireOk es a (Forward.forward gs [false]) b r
      (Nat.le_trans (Nat.le_add_right _ _) h) (Nat.le_trans (Nat.le_add_left _ _) h)
    let z := Circuit.update es b a
    exact v.append (ih z.fst z.snd (Nat.le_trans (roomStep es b a _) h))
theorem runLoop {d : Nat} (gs : Gates) (es : Entries) (b : Bits) (r : Bank)
    (h : (Ledger.tape es).length + (Forward.forward gs [false]).length ≤ d) :
    Good d Circuit.loop (desk es (Forward.forward gs [false]) b r)
      (endState (evaluate gs es b) r) :=
  Forge.Walk.exit (front (evaluate gs es b).fst) [] ((evaluate gs es b).snd::[]::[]::[]::r)
    (walk gs es b r h) (Nat.le_trans (timeBound gs) (Nat.le_trans (Nat.le_add_left _ _) h))
#print axioms timeBound
#print axioms walk
#print axioms runLoop
end SatReview.Gen.Hist.VM.Circuit
