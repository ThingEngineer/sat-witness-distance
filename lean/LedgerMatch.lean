import LedgerSpec
namespace SatReview.Gen.Hist.VM.Ledger
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem writeHit (d : Nat) (k t : Bits) (old y hit v : Bool) (r : Bank) :
    Good d (decideHit hit v) (desk k t old y r) (desk k t (old || hit) (pick old y hit v) r) := by
  cases hit with
  | false => cases old <;> exact idle d _
  | true =>
    apply chooseBit [[],k,[],t] [] ([y]::r) old (fun b =>
      put 4 true ;; (if b then pass else eat 5 ;; put 5 v))
    have a := write d [[],k,[],t] [] ([y]::r) true
    cases old with
    | true => exact a.next (idle d _)
    | false =>
      exact a.next ((dropBit d [[],k,[],t,[true]] [] r y).next
        (write d [[],k,[],t,[true]] [] r v))
theorem update (d : Nat) (k t : Bits) (old y hit v : Bool) (r : Bank) :
    Good d (Forge.fork 0 (fun h => Forge.fork 3 (decideHit h)))
      ([hit]::k::[]::(v::t)::[old]::[y]::r) (desk k t (old || hit) (pick old y hit v) r) :=
  chooseBit [] [] (k::[]::(v::t)::[old]::[y]::r) hit (fun h => Forge.fork 3 (decideHit h))
    (chooseBit [[],k,[]] t ([old]::[y]::r) v (decideHit hit) (writeHit d k t old y hit v r))
#print axioms writeHit
#print axioms update
end SatReview.Gen.Hist.VM.Ledger
