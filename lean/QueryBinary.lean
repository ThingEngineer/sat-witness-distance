import QueryStreamSize
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
-- Store unsigned indices as high-bit-first binary digits with tags.
-- Working backwards through the literals lets the machine prepend each field.
def high : Bits → Bits → Bits
  | [],t => t
  | v::vs,t => high vs (true::v::t)
def compactField (i : Nat) (v : Bool) (t : Bits) :=
  v::high (digits i i) (false::t)

def compactClause {n : Nat} : Clause n → Bits → Bits
  | [],t => t
  | x::xs,t => compactClause xs (compactField x.idx.val x.sign t)
def compactList {n : Nat} : CNF n → Bits → Bits
  | [],t => t
  | c::g,t => compactList g (compactClause c t)
def compactRows {n : Nat} (g : CNF n) : RowsIn := ⟨n,g.length,compactList g []⟩

def expandCode : Listing :=
  [Ins.take 0 15 1 2,.put 7 false 3,.put 7 true 3,.put 7 true 4,.take 0 12 12 5] ++
    (twiceCode.map (relocate 5) ++
      ([Ins.take 0 4 4 11,.put 4 false 4] ++
        (stash.map (relocate 12) ++ [Ins.take 6 0 0 0])))

theorem doubleHere : Includes expandCode 5 twiceCode :=
  (placedParts (placedParts (placed expandCode)).right).left

theorem stashHere : Includes expandCode 12 stash :=
  (placedParts (placedParts (placedParts (placedParts (placed expandCode)).right).right).right).left

def buf (a h k b : Bits) (i : Nat) (y : Bits) (r : Bank) := mem ⟨a,h,k,b⟩ i 0 y r
def digitTime (D : Nat) := 1+twiceTime D+1+1
#print axioms doubleHere
#print axioms stashHere
end SatReview.Gen.Hist.VM.Query
