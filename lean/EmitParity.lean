import EmitReadOutputs
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
def parity (xs : Signals) (p : Bool) := if odd xs then !p else p
theorem toggle (x : Aux) (xs : Signals) (p : Bool) :
    parity xs (!p) = parity (x::xs) p := by
  unfold parity
  rw [odd]
  cases odd xs <;> cases p <;> rfl

theorem readOutputs {d : Nat} (xs : Signals) (h : Small xs d)
    (g u : Bits) (p : Bool) (r : Bank) :
    Forge.Walk d 0 receiveKey xs.length (prepare (outputBits xs g) u p r)
      (prepare (false::g) (pending xs u) (parity xs p) r) := by
  induction xs generalizing p u with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons x xs ih =>
    have a := receiveOne (outKey x) (outputBits xs g) u p r (h x (List.Mem.head _))
    have b := ih (fun y e => h y (List.Mem.tail _ e)) (token (outKey x) u) (!p)
    rw [toggle x] at b
    have z := a.append b
    rw [Nat.add_comm 1] at z
    exact z

def receiveAll := put 2 false ;; put 5 false ;; each 0 receiveKey
theorem receiveOk {d : Nat} (xs : Signals) (h : Small xs d) (n : xs.length ≤ d)
    (g : Bits) (r : Bank) :
    Good d receiveAll (ready (outputBits xs g) [] [] r)
      (prepare g (pending xs [false]) (odd xs) r) := by
  let b := outputBits xs g
  have f := write d [b,[]] [] ([]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r) false
  have k := write d [b,[],[false],[],[]] [] ([]::[]::[]::[]::[]::[]::[]::[]::r) false
  have w := readOutputs xs h g [false] false r
  have e : parity xs false = odd xs := by unfold parity; cases odd xs <;> rfl
  rw [e] at w
  let u := pending xs [false]
  let p := odd xs
  exact f.next (k.next (Forge.Walk.exit [] g ([]::[p]::[]::[]::u::[]::[]::[]::[]::[]::[]::[]::[]::r) w n))
#print axioms toggle
#print axioms readOutputs
#print axioms receiveOk
end SatReview.Gen.Hist.VM.Emit
