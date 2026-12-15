import HarvestFinish
namespace SatReview.Gen.Hist.VM.Harvest
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def prepare {f : Bits → Nat} (c : Calc f) :=
  Flow.join Survey.measure (Flow.join (Quotas.compute c)
    (Flow.join Move (Flow.join Survey.turn Size)))
def pre (y : Bits) (v : HistoryState) (r : Bank) :=
  Selector.start ⟨[],y,historyBits v,[]⟩ ([]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
theorem prepareOk {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program) (v : HistoryState) (r : Bank) :
    Executes (Harvest.prepare (Active.period q m)) (pre (putCNF g []) v r)
      (arranged (n+1) (instanceAt q g).r (putCNF g []) v r) := by
  let y := putCNF g []
  let t := historyBits v
  let p := Roster.ticks (2^(instanceAt q g).r)
  let h : Head := ⟨[],y,t,[]⟩
  let a : Bank := []::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
  have e : 2^addr (Schedule.params q m) h.y = 2^(instanceAt q g).r :=
    congrArg (fun i => 2^i) (Query.addressExact g q m)
  have b := Quotas.computeOk (Active.period q m) h a
  rw [e] at b
  have k : (counts y).fst = n+1 := congrArg Prod.fst (countExact g)
  have u := MoveOk y t p (tally (Schedule.span y)) (tally (Schedule.width y)) (tally (counts y).fst)
    (Harvest.spare r)
  have c := Survey.turnOk t [] [] [] (counts y).fst
    ([]::[]::[]::[]::[]::[]::p::[]::y::Harvest.spare r)
  have j := SizeOk t (Roster.ticks (counts y).fst) p y (Harvest.spare r)
  have g0 := Flow.link (Survey.measureOk h a) (Flow.link b (Flow.link u (Flow.link c j)))
  have eq := congrArg (fun i => arranged i (instanceAt q g).r (putCNF g []) v r) k
  dsimp only at eq
  rw [← eq]
  exact g0
#print axioms prepareOk
end SatReview.Gen.Hist.VM.Harvest
