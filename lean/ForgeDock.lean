import ForgeSpace
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def context (h : Head) (t : Nat) (s : Bits) : Bank :=
  [h.x,h.y,h.tape,h.level,tally t,[],[],s,tally (Schedule.span h.y),
    tally (Schedule.width h.y),tally (counts h.y).fst]
def incoming (h : Head) (t : Nat) (s : Bits) (x : Input) (r : Bank) :=
  context h t s ++ arena (dataFor x r)
def dockCode := rebase 11 makeReady

theorem atScheduler (h : Head) (t : Nat) (s : Bits) (x : Input) (r : Bank) :
    let w := incoming h t s x r
    Runs dockCode w (setupClock.bound (pack w).length)
      (Query.initial h t s (compact x) [] (spare r)) := by
  have u := runSafe (context h t s) (makeReadyOk x r)
  exact u.grow (monotoneClock setupClock (packedTail (context h t s) (arena (dataFor x r))))

theorem sourceBound (h : Head) (t : Nat) (s : Bits) (x : Input) (r : Bank) :
    h.y.length ≤ (pack (incoming h t s x r)).length := by
  let b := h.tape::h.level::tally t::[]::[]::s::tally (Schedule.span h.y)::
    tally (Schedule.width h.y)::tally (counts h.y).fst::arena (dataFor x r)
  exact Nat.le_trans (frameFits h.y b).left (frameFits h.x (h.y::b)).right
#print axioms atScheduler
#print axioms sourceBound
end SatReview.Gen.Hist.VM.Forge
