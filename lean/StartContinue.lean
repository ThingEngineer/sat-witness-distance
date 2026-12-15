import StartCount
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
-- Reusable interface for the next producer. The rest of the circuit must
-- prepend more records and the terminal output header before invoking Emit.
def staged {e : Nat} (g : CNF (e+1)) (v : HistoryState) (p : Bits) (r : Bank) :=
  arena (retained e p (putCNF g []::historyBits v::[]::ownerBits (rankBus e).reverse::r))

def prefixTape (d : Input) := tape (initialPart d.extra d.limit) [false]
def completeTape (d : Input) (p : Bits) :=
  outputBits (record d).value (tape (remainder d) p)

theorem continueTape (d : Input) :
    completeTape d (prefixTape d) = Emit.encode (gatesFor d) (record d).value := by
  rw [completeTape,prefixTape,Emit.encode,splitAt,tapeJoin]

theorem startsStage {e : Nat} (g : CNF (e+1)) (q : Chance) (v : HistoryState)
    (r : Bank) (coins : Bits) :
    let d := atStage (instanceAt q g) v
    run producer (pack (incoming g v [false] r)) coins =
      (true,pack (staged g v (prefixTape d) r)) :=
  startExact g v [false] r coins

theorem continuedStreams (d : Input) (r : Bank) (coins : Bits) :
    run Emit.machine (pack (arena (Emit.start (completeTape d (prefixTape d)) r))) coins =
      (true,pack (arena (streams d r))) := by
  rw [continueTape]
  exact gateToStreams d r coins

theorem continuedClauses (d : Input) (r : Bank) (coins : Bits) :
    run clauseDevice (pack (arena (Emit.start (completeTape d (prefixTape d)) r))) coins =
      (true,pack (arena (Forge.result d r))) := by
  rw [continueTape]
  exact clauseExact d r coins
#print axioms continueTape
#print axioms startsStage
#print axioms continuedStreams
#print axioms continuedClauses
end SatReview.Gen.Hist.VM.Start
