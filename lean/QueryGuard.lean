import QueryCall
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
def checkBlock (p : Params) := connect (program (needExpr p)) probe
def checkTime (p : Params) (s n : Nat) :=
  effort s n (needExpr p) + probeTime (evalAt s n (needExpr p)) 0
def rejected (x : Bits) (n : Nat) (r : Bank) :=
  denied ([]::rev x []::tally x.length::tally n::r)

theorem enough (p : Params) (x b : Bits) (n : Nat) (r : Bank)
    (h : evalAt x.length n (needExpr p) ≤ b.length) :
    Runs (checkBlock p) (measured x b n r) (checkTime p x.length n) (measured x b n r) :=
  (compute (needExpr p) ⟨[],[],[],b⟩ x.length n (rev x []) r).thenRun (probeGood _ _ [] _ h)

theorem short (p : Params) (x b : Bits) (n : Nat) (r : Bank)
    (h : b.length < evalAt x.length n (needExpr p)) :
    Runs (checkBlock p) (measured x b n r) (checkTime p x.length n) (rejected x n r) :=
  (compute (needExpr p) ⟨[],[],[],b⟩ x.length n (rev x []) r).thenRun (probeBad _ _ [] _ h)

def checked (p : Params) (ops : Code) :=
  connect (checkBlock p) (guardCode (invoke p ops))
def checkedTime (p : Params) (s n t : Nat) :=
  checkTime p s n + (2+invokeTime p s n t)

theorem checkedGood (p : Params) (ops : Code) (x b : Bits) (n : Nat) (r : Bank)
    (h : evalAt x.length n (needExpr p) ≤ b.length) :
    Runs (checked p ops) (measured x b n r) (checkedTime p x.length n b.length)
      (released x (replies p ops x b n) n r) :=
  (enough p x b n r h).thenRun ((enter (invokeRun p ops x b n r h)).grow
    (Nat.add_le_add_right (by decide : 1 ≤ 2) _))

theorem checkedShort (p : Params) (ops : Code) (x b : Bits) (n : Nat) (r : Bank)
    (h : b.length < evalAt x.length n (needExpr p)) :
    Runs (checked p ops) (measured x b n r) (checkedTime p x.length n b.length)
      (rejected x n r) :=
  (short p x b n r h).thenRun ((skip _ _).grow (Nat.le_add_right _ _))
#print axioms enough
#print axioms short
#print axioms checkedGood
#print axioms checkedShort
end SatReview.Gen.Hist.VM.Query
