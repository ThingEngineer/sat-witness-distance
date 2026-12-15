import QueryGuard
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
def cleanup := connect (empty 7) (connect (empty 8) (empty 9))
def tidyTime (s n : Nat) := s+1+(s+1+(n+1))
def output (f w : Bits) (r : Bank) : Bank :=
  f::[]::[]::[]::[]::[]::w::[]::[]::[]::r

theorem clear (x f w : Bits) (s n : Nat) (r : Bank) (l : s ≤ x.length) :
    Runs cleanup (f::[]::[]::[]::[]::[]::w::rev x []::tally s::tally n::r)
      (tidyTime x.length n) (output f w r) := by
  have a := emptyRun [f,[],[],[],[],[],w] (rev x []) (tally s::tally n::r)
  have b := emptyRun [f,[],[],[],[],[],w,[]] (tally s) (tally n::r)
  have c := emptyRun [f,[],[],[],[],[],w,[],[]] (tally n) r
  rw [revLen,List.length_nil,Nat.add_zero] at a
  rw [tallyLen] at b c
  exact a.thenRun ((b.grow (Nat.succ_le_succ l)).thenRun c)

def pipeline (p : Params) (ops : Code) :=
  connect encodeRows (connect (checked p ops) cleanup)

def runTime (p : Params) (s n t : Nat) :=
  encodeTime s + (checkedTime p s n t + tidyTime s n)

def report (p : Params) (ops : Code) (x b : Bits) (n : Nat) (r : Bank) : Bank :=
  if evalAt x.length n (needExpr p) ≤ b.length then output [] (replies p ops x b n) r
  else output [true] [] r

theorem pipelineRun {a : Nat} (g : CNF a) (h : trueTriples g) (p : Params) (ops : Code)
    (b : Bits) (n : Nat) (r : Bank) :
    let x := putCNF g []
    Runs (pipeline p ops) (start (rowsOf g) b n r) (runTime p x.length n b.length)
      (report p ops x b n r) := by
  let x := putCNF g []
  have z := encodeRun g h b (tally n::r)
  dsimp only
  unfold report
  cases Nat.lt_or_ge b.length (evalAt x.length n (needExpr p)) with
  | inl l =>
    rw [if_neg (Nat.not_le_of_gt l)]
    exact z.thenRun ((checkedShort p ops x b n r l).thenRun (clear x [true] [] _ n r (Nat.le_refl _)))
  | inr l =>
    rw [if_pos l]
    exact z.thenRun ((checkedGood p ops x b n r l).thenRun (clear x [] _ 0 n r (Nat.zero_le _)))
#print axioms clear
#print axioms pipelineRun
end SatReview.Gen.Hist.VM.Query
