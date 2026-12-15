import GuardedProbe
namespace SatReview.Gen.Hist.VM.Guarded
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def flag {f : Bits → Nat} (c : Calc f) :=
  Flow.join Survey.measure (Flow.join (Quotas.compute c) Guarded.finish)
def pad (r : Bank) : Bank := []::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
def registered (b : Bool) (y : Bits) (v : HistoryState) (r : Bank) :=
  marked b y (historyBits v) (Guarded.pad r)
theorem flagOk {f : Bits → Nat} (c : Calc f) (y : Bits) (v : HistoryState) (r : Bank) :
    Executes (flag c) (Active.desk y v r) (registered (test (f y) v.snd) y v r) := by
  let h : Head := ⟨[],y,historyBits v,[]⟩
  let t := Guarded.pad r
  exact Flow.link (Survey.measureOk h t) (Flow.link (Quotas.computeOk c h t) (finishOk y v (f y) t))
#print axioms flagOk
end SatReview.Gen.Hist.VM.Guarded
