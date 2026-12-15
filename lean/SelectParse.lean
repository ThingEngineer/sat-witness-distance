import SelectChoice
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
-- Only count. An unfinished token or trailing junk does not assert validity.
inductive Phase where
  | head | clause | lit | idx | sign | finished

open Phase
def next : Phase → Bool → Phase
  | head,true => head
  | head,false => clause
  | clause,true => lit
  | clause,false => finished
  | lit,true => idx
  | lit,false => clause
  | idx,true => idx
  | idx,false => sign
  | sign,_ => lit
  | finished,_ => finished

def nv : Phase → Bool → Nat
  | head,true => 1
  | _,_ => 0

def nc : Phase → Bool → Nat
  | clause,true => 1
  | _,_ => 0

def count (p : Phase) : Bits → Nat × Nat
  | [] => (0,0)
  | v::t =>
    let z := count (next p v) t
    (z.fst + nv p v,z.snd + nc p v)

theorem countHead (n : Nat) (x : Bits) :
    count head (unary n x) = ((count clause x).fst+n,(count clause x).snd) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have l (t : Bits) : count head (true::t) = ((count head t).fst+1,(count head t).snd) := rfl
    rw [unary,l,ih]
    rfl

theorem countIndex (n : Nat) (v : Bool) (x : Bits) :
    count idx (unary n (v::x)) = count lit x := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

theorem countClause {n : Nat} (c : Clause n) (x : Bits) :
    count lit (putList putLit c x) = count clause x := by
  induction c with
  | nil => rfl
  | cons v c ih => exact (countIndex v.idx.val v.sign (putList putLit c x)).trans ih

theorem countBody {n : Nat} (g : CNF n) : count clause (body g []) = (0,g.length) := by
  induction g with
  | nil => rfl
  | cons c g ih =>
    have l (t : Bits) : count clause (true::t) = ((count lit t).fst,(count lit t).snd+1) := rfl
    have e : body (c::g) [] = true::putList putLit c (body g []) := rfl
    rw [e,l,countClause,ih,List.length_cons]

def counts (y : Bits) := count head y

theorem countExact {n : Nat} (g : CNF n) : counts (putCNF g []) = (n,g.length) := by
  have h := countHead n (body g [])
  rw [countBody] at h
  dsimp only at h
  rw [Nat.zero_add] at h
  exact h
#print axioms countHead
#print axioms countIndex
#print axioms countClause
#print axioms countBody
#print axioms countExact
end SatReview.Gen.Hist.VM.Selector
