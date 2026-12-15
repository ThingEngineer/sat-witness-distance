import AddressingScale
namespace SatReview.Gen.Hist.VM.Addressing
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem split {d : Nat} {x : Aux} {xs : Signals} (l : (Signal.data (x::xs)).length ≤ d) :
    (outKey x).length ≤ d ∧ (Signal.data xs).length ≤ d :=
  Matrix.divide (outKey x) (Signal.data xs) l
theorem size (xs : Signals) : xs.length ≤ (Signal.data xs).length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have t : Signal.data (x::xs) = packetWord (outKey x) (Signal.data xs) := rfl
    rw [t,packetLen,Nat.add_comm (2*_+1)]
    exact Nat.le_trans (Nat.succ_le_succ ih) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _)
def turn := put 4 false ;; each 5 Columns.Turn
theorem order {d : Nat} (xs ys : Signals) (g i : Bits) (r : Bank)
    (l : (Signal.data xs).length ≤ d) :
    Forge.Walk d 5 Columns.Turn xs.length
      (Columns.stack g i (Signal.data xs) (outputBits ys []) (Roster.ticks xs.length::r))
      (Columns.stack g i [] (outputBits (List.reverseAux xs ys) []) ([false]::r)) := by
  induction xs generalizing ys with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons x xs ih =>
    have k := Addressing.split (x:=x) (xs:=xs) l
    let s := Roster.ticks xs.length
    let u := outputBits ys []
    have h := once [g,i,Signal.data (x::xs),[],u] s r
      (Columns.TurnOk g i (outKey x) (Signal.data xs) u (s::r) k.left)
    have t := h.append (ih (x::ys) k.right)
    rw [Nat.add_comm 1] at t
    exact t
theorem turnOk {d : Nat} (xs : Signals) (g i : Bits) (r : Bank)
    (l : (Signal.data xs).length ≤ d) :
    Good d Addressing.turn (cells g i (Signal.data xs) xs.length ++ r)
      (Columns.stack g i [] (outputBits xs.reverse []) ([]::r)) :=
  (write d [g,i,Signal.data xs,[]] [] (Roster.ticks xs.length::r) false).next
    (Forge.Walk.exit [g,i,[],[],outputBits xs.reverse []] [] r
      (order xs [] g i r l) (Nat.le_trans (Addressing.size xs) l))
#print axioms split
#print axioms size
#print axioms order
#print axioms turnOk
end SatReview.Gen.Hist.VM.Addressing
