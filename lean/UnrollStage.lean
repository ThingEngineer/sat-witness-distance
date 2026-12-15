import UnrollRange
namespace SatReview.Gen.Hist.VM.Unroll
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def stage (L : Nat) := Flow.join reader (Rebuild.whole L)
def nextData (a : Flow.Data) (m : MapData) : Flow.Data :=
  ⟨a.e,(Rebuild.restored a).next,a.n,(Rebuild.restored a).value,m,a.j⟩

variable {n L : Nat} {a : Flow.Data} {g : Bits} {f : CNF n}
theorem stageOk (h : Cross.Legal a g f L) (t : Bits) (r : Bank) :
    Executes (stage L) (raw a g (putCNF f []) t r)
      (Rebuild.exitBank a g (putCNF f []::t::r)) :=
  Flow.link (readOk a g (putCNF f []) t r) (Rebuild.mapRun h (t::r))

theorem stageExact (h : Cross.Legal a g f L) (t : Bits) (r : Bank) (coins : Bits) :
    run (Flow.program (stage L)) (VM.pack (arena (raw a g (putCNF f []) t r))) coins =
      (true,VM.pack (arena (Rebuild.exitBank a g (putCNF f []::t::r)))) :=
  Flow.execute (stageOk h t r) coins

theorem nextOk (h : Cross.Legal a g f L) (m : MapData) (l : m.kept.length ≤ 2^a.j) :
    Cross.Legal (nextData a m) (tape (Rebuild.records a) g) f L :=
  ⟨⟨(outSize h).left,(outSize h).right,(continues h).left,(continues h).right⟩,
    h.height,l,h.width⟩
#print axioms stageOk
#print axioms stageExact
#print axioms nextOk
end SatReview.Gen.Hist.VM.Unroll
