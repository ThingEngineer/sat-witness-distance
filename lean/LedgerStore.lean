import LedgerRead
namespace SatReview.Gen.Hist.VM.Ledger
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def parity (x : Bits) := Ballot.firstBit x
theorem plain (x : Wire) : parity (digitsOf x) = x.plain := by
  cases x with
  | mk i p v =>
    cases i with
    | zero => cases p <;> rfl
    | succ i =>
      cases p with
      | false => exact congrArg parity (Grove.evenForm (Nat.succ_pos i))
      | true => exact congrArg parity (Grove.oddForm (Nat.succ_pos i))
def mark (p : Bool) := wipe 1 ;; put 9 p ;; put 9 true
def store := Forge.fork 5 (fun v => put 9 v) ;; Forge.fork 1 mark
def output (t w u : Bits) (r : Bank) : Bank := []::[]::[]::[]::[]::[]::t::[]::w::u::r
theorem storeOk {d : Nat} (x t w u : Bits) (v : Bool) (r : Bank) (l : x.length ≤ d) :
    Good d store ([]::x::[]::[]::[]::[v]::t::[]::w::u::r)
      (Ledger.output t w (true::parity x::v::u) r) := by
  have a := chooseBit [[],x,[],[],[]] [] (t::[]::w::u::r) v (fun b => put 9 b)
    (write d [[],x,[],[],[],[],t,[],w] u r v)
  apply a.next
  have z (b : Bool) (y : Bits) (p : y.length ≤ d) :=
    (clearAt [[]] y ([]::[]::[]::[]::t::[]::w::(v::u)::r) p).next
      ((write d [[],[],[],[],[],[],t,[],w] (v::u) r b).next
        (write d [[],[],[],[],[],[],t,[],w] (b::v::u) r true))
  cases x with
  | nil => exact Start.chooseEmpty [[]] _ mark (z false [] l)
  | cons b y => exact chooseBit [[]] y _ b mark (z b y (Nat.le_of_succ_le l))
#print axioms plain
#print axioms storeOk
end SatReview.Gen.Hist.VM.Ledger
