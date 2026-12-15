import LedgerWalk
namespace SatReview.Gen.Hist.VM.Ledger
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def blocks := put 8 false ;; put 9 false ;; each 7 Flip ;; each 8 Ledger.scan
def writer : Piece := ⟨blocks.code,Forge.price blocks⟩
def init (xs : Bus) (es : Entries) (v : Bool) (r : Bank) :=
  home (Ledger.tape es) (ownerBits xs) [] ([]::[v]::r)
def finish (es : Entries) (v : Bool) (u : Bits) (r : Bank) :=
  Ledger.output (Ledger.tape es) [] u ([v]::r)
theorem renderOk (xs : Bus) (es : Entries) (v : Bool) (r : Bank) :
    Executes writer (Ledger.init xs es v r)
      (Ledger.finish es v (Ledger.render es v xs [false]) r) := by
  let t := Ledger.tape es
  let x := Ledger.init xs es v r
  let d := Flow.mass x
  have a : (ownerBits xs).length ≤ d := Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  have b : t.length ≤ d := Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  have p : [v].length ≤ d := Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
  have h := Nat.le_trans (Replay.busLength xs) a
  have u := Forge.Walk.exit [[],[],[],[],[],[],t] []
    (Ledger.pending xs [false]::[false]::[v]::r) (outbound xs t [false] ([false]::[v]::r) a) h
  have z := Forge.Walk.exit [[],[],[],[],[],[],t,[]] []
    (Ledger.render es v xs [false]::[v]::r) (inbound xs es v [false] [false] r a b p) h
  apply Flow.charge (p:=blocks)
  exact (write d [[],[],[],[],[],[],t,ownerBits xs] [] ([]::[v]::r) false).next
    ((write d [[],[],[],[],[],[],t,ownerBits xs,[false]] [] ([v]::r) false).next (u.next z))
#print axioms renderOk
end SatReview.Gen.Hist.VM.Ledger
