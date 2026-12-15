import PollVote
namespace SatReview.Gen.Hist.VM.Ledger
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
abbrev Entries := List (Bits × Bool)
def tape : Entries → Bits
  | [] => [false]
  | (x,v)::xs => token x (v::Ledger.tape xs)
def find (key : Bits) (base : Bool) : Entries → Bool
  | [] => base
  | (x,v)::xs => if witness key x then v else Ledger.find key base xs
theorem self (k : Bits) (v b : Bool) (xs : Entries) :
    Ledger.find k b ((k,v)::xs) = v := by rw [Ledger.find,if_pos ((witnessLaw k k).mpr rfl)]
theorem other (k x : Bits) (v b : Bool) (xs : Entries) (h : k ≠ x) :
    Ledger.find k b ((x,v)::xs) = Ledger.find k b xs := by
  rw [Ledger.find,if_neg (fun e => h ((witnessLaw k x).mp e))]
theorem len (xs : Entries) : xs.length ≤ (Ledger.tape xs).length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons p xs ih =>
    cases p with
    | mk x v =>
      rw [List.length_cons,Ledger.tape,token,List.length_cons,packetLen,List.length_cons]
      exact Nat.succ_le_succ (Nat.le_trans (Nat.le_trans ih (Nat.le_succ _)) (Nat.le_add_left _ _))
def decideHit (hit v : Bool) := if hit then Forge.fork 4 (fun old =>
    put 4 true ;; (if old then pass else eat 5 ;; put 5 v)) else pass
def item := fetch 3 2 ;; two 1 2 ;; wipe 2 ;; Forge.fork 0 (fun hit => Forge.fork 3 (decideHit hit))
def desk (k t : Bits) (old y : Bool) (r : Bank) : Bank := []::k::[]::t::[old]::[y]::r
def pick (old y hit v : Bool) := if old then y else if hit then v else y
#print axioms self
#print axioms other
#print axioms len
end SatReview.Gen.Hist.VM.Ledger
