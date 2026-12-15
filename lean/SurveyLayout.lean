import SurveyStore
namespace SatReview.Gen.Hist.VM.Survey
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def scratch (r : Bank) : Bank := []::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
def fromBits (y u : Bits) (r : Bank) := Selector.start ⟨[],y,u,[]⟩ (scratch r)
def payload (y u : Bits) (j w : Nat) (r : Bank) :=
  Start.beginAt [false] y u (Replay.space j (Roster.ticks w::r))
def layout := Flow.join turn (Flow.join File (Flow.join turn Store))
theorem layoutOk (y u : Bits) (j : Nat) (r : Bank) :
    Executes layout (cell ⟨[],y,u,[]⟩ j [] (scratch r)) (payload y u j (Schedule.width y) r) := by
  let m := Roster.ticks j
  have a := turnOk [] y u [] j (inputs y (scratch r))
  have b := FileOk y u m (tally (Schedule.span y)) (tally (Schedule.width y)) (tally (counts y).fst) r
  have c := turnOk [] y u [] (Schedule.width y) ([]::[]::[]::[]::[]::[]::[]::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
  have e := StoreOk y u (Roster.ticks (Schedule.width y)) m r
  exact Flow.link a (Flow.link b (Flow.link c e))
def device {f : Bits → Nat} (c : Calc f) := Flow.join measure (Flow.join (compute c) layout)
theorem ready {f : Bits → Nat} (c : Calc f) (y u : Bits) (r : Bank) :
    Executes (device c) (fromBits y u r) (payload y u (f y) (Schedule.width y) r) :=
  Flow.link (measureOk ⟨[],y,u,[]⟩ (scratch r))
    (Flow.link (computeOk c ⟨[],y,u,[]⟩ (scratch r)) (layoutOk y u _ r))
#print axioms layoutOk
#print axioms ready
end SatReview.Gen.Hist.VM.Survey
