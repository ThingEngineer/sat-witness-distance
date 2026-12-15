import LedgerTags
namespace SatReview.Gen.Hist.VM.Ledger
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem patternEq {es : Entries} {a g : Env} {c j : Nat} (p : Valid es a c j)
    (z : g 0 = false) (h : 0 < c) (xs : Bus) (e : InScope (tagged (Names.close g c)) j xs) :
    Ledger.render es (!(a 0)) xs [false] = Ballot.pattern a c xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Ledger.render,tag,tagEq p z h x e.left,ih e.right]
    rfl
def base (d : Input) (i : Nat) := !(scoreEnv d i 0)
theorem generate (d : Input) (i : Nat) (es : Entries) (r : Bank)
    (p : Valid es (scoreEnv d i) (cutoff d) (record d).next) :
    Executes writer (Ledger.init (owners d) es (Ledger.base d i) r)
      (Ledger.finish es (Ledger.base d i) (Ballot.predictions d i) r) := by
  cases ownerTags d with
  | intro g e =>
    have t := renderOk (owners d) es (!(scoreEnv d i 0)) r
    rw [patternEq p e.left (rankScope d).right _ e.right] at t
    exact t
#print axioms patternEq
#print axioms generate
end SatReview.Gen.Hist.VM.Ledger
