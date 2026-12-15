import LedgerMatch
namespace SatReview.Gen.Hist.VM.Ledger
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem itemOk {d : Nat} (k x t : Bits) (old y v : Bool) (r : Bank)
    (a : k.length ≤ d) (l : x.length ≤ d) :
    Good d Ledger.item (desk k (packetWord x (v::t)) old y r)
      (desk k t (old || witness k x) (pick old y (witness k x) v) r) := by
  have h0 := fetchAt (i:=3) (j:=2) (F:=fun U V => []::k::V::U::[old]::[y]::r)
    ⟨fun V => ⟨[[],k,V],[old]::[y]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],k],U::[old]::[y]::r,rfl,fun _ => rfl⟩⟩ (x) ((v::t)) (l)
  have b := testAt (i:=0) (j:=1) (F:=fun U V => U::V::(v::t)::[old]::[y]::r)
    ⟨fun V => ⟨[],V::(v::t)::[old]::[y]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U],(v::t)::[old]::[y]::r,rfl,fun _ => rfl⟩⟩ k x [] a l
  have c := clearAt [[witness k x],k] x ((v::t)::[old]::[y]::r) l
  exact h0.next (b.next (c.next (Ledger.update d k t old y (witness k x) v r)))
def answer (k : Bits) (xs : Entries) (old y : Bool) :=
  if old then y else Ledger.find k y xs
def hit (k : Bits) (xs : Entries) (old : Bool) :=
  if old then true else Ledger.find k false (xs.map (fun p => (p.fst,true)))
theorem answerStep (k x : Bits) (xs : Entries) (old y v : Bool) :
    answer k ((x,v)::xs) old y =
      answer k xs (old || witness k x) (pick old y (witness k x) v) := by
  rw [answer,answer,Ledger.find]
  cases old <;> cases witness k x <;> rfl
theorem hitStep (k x : Bits) (xs : Entries) (old v : Bool) :
    hit k ((x,v)::xs) old = hit k xs (old || witness k x) := by
  rw [hit,hit,List.map]
  dsimp only
  rw [Ledger.find]
  cases old <;> cases witness k x <;> rfl
#print axioms itemOk
#print axioms answerStep
#print axioms hitStep
end SatReview.Gen.Hist.VM.Ledger
