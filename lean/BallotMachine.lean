import BallotTest
namespace SatReview.Gen.Hist.VM.Ballot
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def endCode := wipe 1 ;; Ballot.cmp ;; respond
def finish : Piece := ⟨endCode.code,Forge.price endCode⟩
theorem finishOk (u : Bits) (n s : Nat) (r : Bank) :
    Executes Ballot.finish (cells [] u n s r) (result (decide (n < s)) r) := by
  let x := cells [] u n s r
  have a : u.length ≤ Flow.mass x := Flow.field (x:=x) (.tail _ (.head _))
  have b : (Roster.ticks n).length ≤ Flow.mass x := Flow.field (x:=x) (.tail _ (.tail _ (.head _)))
  have c : (markers s []).length ≤ Flow.mass x := Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.head _))))
  rw [markersLen] at c
  apply Flow.charge (p:=endCode)
  exact (clearAt [[]] u (Roster.ticks n::markers s []::r) a).next
    ((cancel s r (Character.marks b)).next (test r c))
def machine := Flow.join process Ballot.finish
theorem runScore (a : Env) (c : Nat) (xs : Bus) (u : Bits) (n : Nat) (r : Bank) :
    Executes machine (cells (pattern a c xs) u n 0 r)
      (result (decide (edge xs n < total a c xs u 0)) r) :=
  Flow.link (runLoop a c xs u n 0 r) (finishOk _ _ _ _)
#print axioms finishOk
#print axioms runScore
end SatReview.Gen.Hist.VM.Ballot
