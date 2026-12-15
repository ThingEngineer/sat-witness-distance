import ForgeSmaller
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def streamReady := connect fromStreams.code relocateRows
def streamSetup := (setupBill streamFee.clock).clock
def streamDock := rebase 11 streamReady
def entry (h : Head) (t : Nat) (s : Bits) (x : Input) (r : Bank) :=
  context h t s ++ arena (streams x r)

theorem streamReadyOk (x : Input) (r : Bank) :
    let a := arena (streams x r)
    Runs streamReady a (streamSetup.bound (pack a).length)
      (waiting (compact x) [] (spare r)) :=
  joinCharge streamFee.clock (streamRegister x r) (relocateOk x r)

theorem streamDockOk (h : Head) (t : Nat) (s : Bits) (x : Input) (r : Bank) :
    let w := entry h t s x r
    Runs streamDock w (streamSetup.bound (pack w).length)
      (Query.initial h t s (compact x) [] (spare r)) := by
  have u := runSafe (context h t s) (streamReadyOk x r)
  exact u.grow (monotoneClock streamSetup (packedTail (context h t s) (arena (streams x r))))

theorem entrySmaller (h : Head) (t : Nat) (s : Bits) (x : Input) (r : Bank) :
    (pack (entry h t s x r)).length ≤ (pack (incoming h t s x r)).length := by
  rw [entry,incoming,packPlus,packPlus]
  exact Nat.add_le_add_left (smaller x r) _

theorem entrySource (h : Head) (t : Nat) (s : Bits) (x : Input) (r : Bank) :
    h.y.length ≤ (pack (entry h t s x r)).length := by
  let b := h.tape::h.level::tally t::[]::[]::s::tally (Schedule.span h.y)::
    tally (Schedule.width h.y)::tally (counts h.y).fst::arena (streams x r)
  exact Nat.le_trans (frameFits h.y b).left (frameFits h.x (h.y::b)).right
#print axioms streamReadyOk
#print axioms streamDockOk
#print axioms entrySmaller
#print axioms entrySource
end SatReview.Gen.Hist.VM.Forge
