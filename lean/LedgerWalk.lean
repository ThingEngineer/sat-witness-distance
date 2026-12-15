import LedgerScan
namespace SatReview.Gen.Hist.VM.Ledger
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {d : Nat}
theorem outbound (xs : Bus) (t u : Bits) (r : Bank) (h : (ownerBits xs).length ≤ d) :
    Forge.Walk d 7 Flip xs.length (home t (ownerBits xs) u r)
      (home t [false] (Ledger.pending xs u) r) := by
  induction xs generalizing u with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons x xs ih =>
    have b := sizes x xs h
    have v := once [[],[],[],[],[],[],t] (packetWord (digitsOf x) (ownerBits xs)) (u::r)
      (FlipOk t (digitsOf x) (ownerBits xs) u r b.left)
    have z := v.append (ih (token (digitsOf x) u) b.right)
    rw [Nat.add_comm 1] at z
    exact z
theorem inbound (xs : Bus) (es : Entries) (v : Bool) (w u : Bits) (r : Bank)
    (h : (ownerBits xs).length ≤ d) (l : (Ledger.tape es).length ≤ d) (p : 1 ≤ d) :
    Forge.Walk d 8 Ledger.scan xs.length
      (Ledger.output (Ledger.tape es) (Ledger.pending xs w) u ([v]::r))
      (Ledger.output (Ledger.tape es) w (Ledger.render es v xs u) ([v]::r)) := by
  induction xs generalizing w with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons x xs ih =>
    have b := sizes x xs h
    have z := ih (token (digitsOf x) w) b.right
    have a := once [[],[],[],[],[],[],Ledger.tape es,[]] (packetWord (digitsOf x) w)
      (Ledger.render es v xs u::[v]::r)
      (scanOk x es v w (Ledger.render es v xs u) r b.left l p)
    exact z.append a
#print axioms outbound
#print axioms inbound
end SatReview.Gen.Hist.VM.Ledger
