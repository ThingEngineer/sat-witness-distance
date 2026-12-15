import CrossBody
namespace SatReview.Gen.Hist.VM.Cross
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def spliceP : Piece := ⟨Splice.spliceCode.code,Splice.fee.clock⟩
def ready (a : Flow.Data) (g : Bits) (r : Bank) :=
  Splice.result (divided a).value.fst (found a).value (a.n+1) a.j (suffix a g r)

variable {n L : Nat} {a : Flow.Data} {g : Bits} {f : CNF n}
theorem spliceRuns (h : Legal a g f L) (r : Bank) :
    Executes spliceP (atBody a g r) (ready a g r) := by
  have u := Divider.stable (Divider.capacityOk h.frame r) (a.n+1) (Nat.le_refl _)
  have len : a.n+1-a.j ≤ (divided a).value.fst.length :=
    Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_eq u.count.symm)
  have t := Splice.room _ _ _ _ (suffix a g r) h.width (outputKeys a).left len
  let s := Flow.mass (atBody a g r)
  exact t.sound.grow (Nat.le_trans (Splice.spliceCode.paid.covers s) (Splice.fee.covers s))

def start (a : Flow.Data) (g : Bits) (r : Bank) := Flow.entry a g ([]::r)
def runToBody (L : Nat) := Flow.join Keep (Flow.join pipeline
  (Flow.join (search L) (Flow.join middle spliceP)))

theorem runs (h : Legal a g f L) (r : Bank) :
    Executes (runToBody L) (start a g (putCNF f []::r)) (ready a g (putCNF f []::r)) := by
  let t := putCNF f []::r
  have k := KeepOk (Forge.binary a.m.q) (Mask.table a.m.kept) (Roster.ticks a.j) g (valKey a.i)
    (valKey (a.e+1)) (valKey (a.e+2)) (Trial.pack a.x.reverse []) (Roster.ticks a.n) t
  have p := pipeOk h.frame (Roster.ticks a.j::t)
  exact Flow.link k (Flow.link p (Flow.link (findOk h r) (Flow.link (midOk a g t) (spliceRuns h t))))

theorem bodyExact (h : Legal a g f L) (r : Bank) (coins : Bits) :
    run (Flow.program (runToBody L)) (VM.pack (arena (start a g (putCNF f []::r)))) coins =
      (true,VM.pack (arena (ready a g (putCNF f []::r)))) :=
  Flow.execute (runs h r) coins
#print axioms spliceRuns
#print axioms runs
#print axioms bodyExact
end SatReview.Gen.Hist.VM.Cross
