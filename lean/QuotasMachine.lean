import QuotasKeep
namespace SatReview.Gen.Hist.VM.Quotas
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def pair {f g : Bits → Nat} (c : Calc f) (d : Calc g) :=
  Flow.join (countVotes c) (Flow.join (Quotas.compute d) Quotas.finish)
theorem paired {f g : Bits → Nat} (c : Calc f) (d : Calc g) (h : Head)
    (v : HistoryState) (r : Bank) (e : h.tape = historyBits v) :
    Executes (pair c d) (Schedule.cell h 0 [] ([]::[]::r))
      (Schedule.cell h 0 [] (Roster.ticks (f h.y)::Roster.ticks (g h.y*v.fst.length)::r)) :=
  Flow.link (countOk c h r)
    (Flow.link (Quotas.computeOk d h (Roster.ticks (f h.y)::[]::r)) (finishOk h _ v _ r e))
def writer {f g u : Bits → Nat} (c : Calc f) (d : Calc g) (l : Calc u) :=
  Flow.join Survey.measure (Flow.join (Quotas.compute l) (Flow.join Keep (pair c d)))
def input (h : Head) (r : Bank) := Selector.start h ([]::[]::[]::r)
def output (h : Head) (k n j : Nat) (r : Bank) :=
  Schedule.cell h 0 [] (Roster.ticks k::Roster.ticks n::Roster.ticks j::r)
theorem written {f g u : Bits → Nat} (c : Calc f) (d : Calc g) (l : Calc u)
    (h : Head) (v : HistoryState) (r : Bank) (e : h.tape = historyBits v) :
    Executes (writer c d l) (Quotas.input h r)
      (Quotas.output h (f h.y) (g h.y*v.fst.length) (u h.y) r) :=
  Flow.link (Survey.measureOk h ([]::[]::[]::r))
    (Flow.link (Quotas.computeOk l h ([]::[]::[]::r))
      (Flow.link (KeepOk h.x h.y h.tape h.level _ _ _ _ r) (paired c d h v (Roster.ticks (u h.y)::r) e)))
#print axioms paired
#print axioms written
end SatReview.Gen.Hist.VM.Quotas
