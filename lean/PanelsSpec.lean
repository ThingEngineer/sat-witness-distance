import DuplexSuffix
namespace SatReview.Gen.Hist.VM.Panels
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def pairs (b : Gen.Block) (c : Nat) := copyPairs [b] [b] c
def done (b : Gen.Block) (xs : Signals) (i c : Nat) := terminals xs (pairs b c) i
def printed (b : Gen.Block) (xs : Signals) (i c : Nat) (g : Bits) :=
  tape (terminalsLog xs (pairs b c) i).gates g
def written (b : Gen.Block) (xs : Signals) (i c : Nat) (u : Bits) :=
  pending (Panels.done b xs i c).value u
def edge (b : Gen.Block) (xs : Signals) (i : Nat) (g : Bits) :=
  tape (Duplex.records b xs i) g
def out (b : Gen.Block) (xs : Signals) (i : Nat) (u : Bits) :=
  pending (Duplex.product b xs i).value u
theorem printStep (b : Gen.Block) (xs : Signals) (i c : Nat) (g : Bits) :
    printed b xs i (c+1) g =
      printed b (Duplex.rest b xs) (Duplex.product b xs i).next c (edge b xs i g) := by
  rw [printed,pairs,copyPairs,Duplex.logStep,tapeJoin]
  rfl
theorem writeStep (b : Gen.Block) (xs : Signals) (i c : Nat) (u : Bits) :
    written b xs i (c+1) u =
      written b (Duplex.rest b xs) (Duplex.product b xs i).next c (out b xs i u) := by
  rw [written,Panels.done,pairs,copyPairs,Duplex.outputStep,Tile.send]
  rfl
def index (b : Gen.Block) (xs : Signals) (i c k : Nat) :=
  let a := axisRun (xs.take k) [b] i
  let t := axisRun ((xs.drop k).take k) [b] a.next
  let z := patch a.value t.value t.next
  (terminals (xs.drop (k+k)) (pairs b c) z.next).next
theorem cursor (b : Gen.Block) (xs : Signals) (i c : Nat) :
    (Panels.done b xs i (c+1)).next =
      (Panels.done b (Duplex.rest b xs) (Duplex.product b xs i).next c).next := by
  have h : (Panels.done b xs i (c+1)).next = Panels.index b xs i c (bitsUsed [b]) := rfl
  have e : bitsUsed [b] = b.width := usedCons b []
  rw [h,e,Duplex.rest,Duplex.dropTwice]
  rfl
#print axioms printStep
#print axioms writeStep
#print axioms cursor
end SatReview.Gen.Hist.VM.Panels
