import ForwardSelect
namespace SatReview.Gen.Hist.VM.Forward
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def step := readFields ;; Forward.select ;; eraseFields
def loop := each 0 Forward.step
theorem onceOk {d : Nat} (a : Gate) (p : allowed a) (g s o : Bits) (r : Bank)
    (h : (Emit.recordBits a g).length ≤ d) :
    Forge.Walk d 0 Forward.step 1 (Emit.ready (true::Emit.recordBits a g) s o r)
      (Emit.ready g (instruction a s) o r) := by
  have l := (fieldsFit (args a) (gateBits a g) h).left
  exact once [] (Emit.recordBits a g) ([]::[]::[]::s::[]::[]::[]::[]::[]::[]::o::[]::[]::r)
    ((Emit.readOk _ l _ s o r).next ((selectOk a p l g s o r).next (eraseOk _ l _ _ o r)))
def boundary (x : Wire) (g : Bits) := true::Emit.recordBits (.pin x) g
theorem stopWalk {d : Nat} (x : Wire) (g s o : Bits) (r : Bank)
    (h : (boundary x g).length ≤ d) :
    Forge.Walk d 0 Forward.step 1 (Emit.ready (boundary x g) s o r) (Emit.ready [false] s o r) := by
  have l := fieldsFit (args (.pin x)) (gateBits (.pin x) g) (Nat.le_of_succ_le h)
  have t := Nat.le_trans (gateRange (.pin x) g).left l.right
  exact once [] (Emit.recordBits (.pin x) g) ([]::[]::[]::s::[]::[]::[]::[]::[]::[]::o::[]::[]::r)
    ((Emit.readOk _ l.left _ s o r).next ((stopOk x g s o r t).next (eraseOk _ l.left _ _ o r)))
theorem walk {d : Nat} (gs : Gates) (p : legal gs) (g s o : Bits) (r : Bank)
    (h : (tape gs g).length ≤ d) :
    Forge.Walk d 0 Forward.step gs.length (Emit.ready (tape gs g) s o r)
      (Emit.ready g (forward gs s) o r) := by
  induction gs generalizing g with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons a gs ih =>
    have l := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (tapeLower gs (true::Emit.recordBits a g)) h)
    exact (ih (fun x hx => p x (.tail _ hx)) _ h).append
      (onceOk a (p a (.head _)) g _ o r (Nat.le_of_succ_le l))
#print axioms onceOk
#print axioms stopWalk
#print axioms walk
end SatReview.Gen.Hist.VM.Forward
