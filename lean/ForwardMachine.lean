import ForwardWalk
namespace SatReview.Gen.Hist.VM.Forward
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def code := outputsCode ;; Forward.loop
def machine : Piece := ⟨Forward.code.code,Forge.price Forward.code⟩
theorem extract {d : Nat} (gs : Gates) (p : legal gs) (x : Wire) (g o : Bits) (r : Bank)
    (h : (tape gs (boundary x g)).length ≤ d) :
    Good d Forward.loop (Emit.ready (tape gs (boundary x g)) [false] o r)
      (Emit.ready [] (forward gs [false]) o r) := by
  have t := Nat.le_trans (tapeLower gs (boundary x g)) h
  have v := (walk gs p _ [false] o r h).append
    (stopWalk x g _ o r (Nat.le_trans (Nat.le_add_left _ _) t))
  exact Forge.Walk.exit [] [] ([]::[]::[]::forward gs [false]::[]::[]::[]::[]::[]::[]::o::[]::[]::r)
    v (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _) t)
theorem runTape (gs : Gates) (p : legal gs) (x : Wire) (g : Bits) (xs : Signals) (r : Bank) :
    Executes machine (Emit.start (outputBits xs (tape gs (boundary x g))) r)
      (Emit.ready [] (forward gs [false]) (ownerBits (spares xs)) r) := by
  let t := tape gs (boundary x g)
  let b := outputBits xs t
  have h : b.length ≤ Flow.mass (Emit.start b r) := Flow.field (x:=Emit.start b r) (.head _)
  have a := outputBounds xs t
  apply Flow.charge (p:=Forward.code)
  exact (outputsOk xs (fun y hy => Nat.le_trans (a.right.right y hy) h)
    (Nat.le_trans a.left h) t r).next (extract gs p x g _ r (Nat.le_trans a.right.left h))
#print axioms extract
#print axioms runTape
end SatReview.Gen.Hist.VM.Forward
