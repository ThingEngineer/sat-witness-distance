import QuotasReady
namespace SatReview.Gen.Hist.VM.Quotas
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def clocked : Piece := ⟨runCode.code,Forge.price runCode⟩
def compute {f : Bits → Nat} (c : Calc f) := Flow.join (Survey.compute c) Survey.turn
def mid (h : Head) (k : Nat) (r : Bank) :=
  Quotas.front h ++ ([]::[]::[]::Roster.ticks k::Schedule.inputs h.y r)
theorem computeOk {f : Bits → Nat} (c : Calc f) (h : Head) (r : Bank) :
    Executes (Quotas.compute c) (Schedule.cell h 0 [] r) (mid h (f h.y) r) :=
  Flow.link (Survey.computeOk c h r)
    (Survey.turnOk h.x h.y h.tape h.level _ (Schedule.inputs h.y r))
def countVotes {f : Bits → Nat} (c : Calc f) := Flow.join (Quotas.compute c) Move
theorem countOk {f : Bits → Nat} (c : Calc f) (h : Head) (r : Bank) :
    Executes (countVotes c) (Schedule.cell h 0 [] ([]::[]::r))
      (Schedule.cell h 0 [] (Roster.ticks (f h.y)::[]::r)) :=
  Flow.link (Quotas.computeOk c h ([]::[]::r)) (MoveOk h.x h.y h.tape h.level _ _ _ _ r)
def finish := Flow.join Ready clocked
theorem finishOk (h : Head) (m : Bits) (v : HistoryState) (k : Nat) (r : Bank)
    (e : h.tape = historyBits v) :
    Executes Quotas.finish (mid h k (m::[]::r))
      (Schedule.cell h 0 [] (m::Roster.ticks (k*v.fst.length)::r)) := by
  let x := bank h m (historyBits v) k 0 r
  have a := ReadyOk h.x h.y h.tape h.level (Roster.ticks k) (tally (Schedule.span h.y))
    (tally (Schedule.width h.y)) (tally (counts h.y).fst) m r
  have p : Executes Ready (mid h k (m::[]::r)) x := by
    show Executes Ready (mid h k (m::[]::r)) (bank h m (historyBits v) k 0 r)
    rw [← e]
    exact a
  exact Flow.link p (Flow.charge (runOk h m v r
    (Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
#print axioms computeOk
#print axioms countOk
#print axioms finishOk
end SatReview.Gen.Hist.VM.Quotas
