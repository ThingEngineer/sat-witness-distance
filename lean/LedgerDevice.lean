import LedgerPrepare
namespace SatReview.Gen.Hist.VM.Ledger
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def program := Prepare ;; Ledger.code
def machine : Piece := ⟨Ledger.program.code,Forge.price Ledger.program⟩
def input (k : Bits) (xs : Entries) (v : Bool) (r : Bank) : Bank :=
  []::k::[]::[]::[]::[v]::Ledger.tape xs::r
theorem lookupOk {d : Nat} (k : Bits) (xs : Entries) (v : Bool) (r : Bank)
    (a : k.length ≤ d) (l : (Ledger.tape xs).length ≤ d) :
    Good d Ledger.program (Ledger.input k xs v r) (Ledger.input k xs (Ledger.find k v xs) r) :=
  (PrepareOk k (Ledger.tape xs) v r l).next (lookup k xs v (Ledger.tape xs::r) a l)
theorem runLookup (k : Bits) (xs : Entries) (v : Bool) (r : Bank) :
    Executes machine (Ledger.input k xs v r) (Ledger.input k xs (Ledger.find k v xs) r) := by
  let x := Ledger.input k xs v r
  exact Flow.charge (lookupOk k xs v r (Flow.field (x:=x) (.tail _ (.head _)))
    (Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
theorem exactLookup (k : Bits) (xs : Entries) (v : Bool) (r : Bank) (coins : Bits) :
    run (Flow.program machine) (VM.pack (arena (Ledger.input k xs v r))) coins =
      (true,VM.pack (arena (Ledger.input k xs (Ledger.find k v xs) r))) :=
  Flow.execute (runLookup k xs v r) coins
#print axioms lookupOk
#print axioms runLookup
#print axioms exactLookup
end SatReview.Gen.Hist.VM.Ledger
