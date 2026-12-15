import SplicePrefix
namespace SatReview.Gen.Hist.VM.Splice
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def spliceCode := each 5 trimStep ;; highCode ;; each 7 Low
def entry (xs ys : Bus) (w j : Nat) (r : Bank) :=
  trimState (buf xs) (buf ys.reverse) w j 0 r
def body (xs ys : Bus) (w j : Nat) := ys ++ xs.take (w-j)
def result (xs ys : Bus) (w j : Nat) (r : Bank) :=
  []::[]::[]::buf (body xs ys w j)::[]::[]::[]::[]::[]::r

theorem spliceOk {d : Nat} (xs ys : Bus) (w j : Nat) (r : Bank)
    (h : (buf xs).length ≤ d) (v : (buf ys.reverse).length ≤ d)
    (l : j ≤ w) (u : w ≤ d) (size : ys.length = j) (len : w-j ≤ xs.length) :
    Good d spliceCode (entry xs ys w j r) (result xs ys w j r) := by
  let b := buf ys.reverse
  let s := xs.take (w-j)
  have z := trimOk (buf xs) b w j r l u
  have f := highOk xs (w-j) b (Roster.ticks j) r h len (Nat.le_trans (Nat.sub_le _ _) u)
  have e : ys.reverse.length = j := (revLength _ []).trans size
  have m : List.reverseAux ys.reverse s = ys++s := Start.mirror ys [] s
  have a := lowWalk ys.reverse s [] r v
  rw [e,m] at a
  exact z.next (f.next (Forge.Walk.exit [[],[],[],buf (ys++s),[],[],[]] [] ([]::r) a
    (Nat.le_trans l u)))
#print axioms spliceOk
end SatReview.Gen.Hist.VM.Splice
