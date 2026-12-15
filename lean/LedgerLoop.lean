import LedgerItem
namespace SatReview.Gen.Hist.VM.Ledger
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def code := each 3 Ledger.item ;; eat 4
theorem walk {d : Nat} (k : Bits) (xs : Entries) (old y : Bool) (r : Bank)
    (a : k.length ≤ d) (l : (Ledger.tape xs).length ≤ d) :
    Forge.Walk d 3 Ledger.item xs.length (desk k (Ledger.tape xs) old y r)
      (desk k [false] (hit k xs old) (answer k xs old y) r) := by
  induction xs generalizing old y with
  | nil => cases old <;> exact Forge.Walk.nil _ _ _ _
  | cons p xs ih =>
    cases p with
    | mk x v =>
      have b := Matrix.divide x (v::Ledger.tape xs) (Nat.le_of_succ_le l)
      have u := once [[],k,[]] (packetWord x (v::Ledger.tape xs)) ([old]::[y]::r)
        (itemOk k x (Ledger.tape xs) old y v r a b.left)
      have t := u.append (ih _ _ (Nat.le_of_succ_le b.right))
      rw [Nat.add_comm 1] at t
      rw [List.length_cons,hitStep,answerStep]
      exact t
theorem lookup {d : Nat} (k : Bits) (xs : Entries) (y : Bool) (r : Bank)
    (a : k.length ≤ d) (l : (Ledger.tape xs).length ≤ d) :
    Good d Ledger.code (desk k (Ledger.tape xs) false y r)
      ([]::k::[]::[]::[]::[Ledger.find k y xs]::r) := by
  let f := hit k xs false
  let v := Ledger.find k y xs
  have u := Forge.Walk.exit [[],k,[]] [] ([f]::[v]::r)
    (walk k xs false y r a l) (Nat.le_trans (Ledger.len xs) l)
  exact u.next (dropBit d [[],k,[],[]] [] ([v]::r) f)
#print axioms walk
#print axioms lookup
end SatReview.Gen.Hist.VM.Ledger
