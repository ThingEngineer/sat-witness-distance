import InspectMachine
namespace SatReview.Gen.Hist.VM.Inspect
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def readyTape (d : Input) (g : CNF d.n) :=
  tape (Resolve.records (req d g)) (tapeAt d)
def nextKey (d : Input) (g : CNF d.n) := (Resolve.checked (req d g)).next
def lastGates (d : Input) (g : CNF d.n) :=
  (scoringLog (rankBus d.extra) d.r d.axes (nextKey d g)).gates

theorem remaining (d : Input) (g : CNF d.n) (h : d.source = unpack g) :
    Replay.restG d = Resolve.records (req d g) ++ lastGates d g := by
  rw [Replay.restG,Resolve.records,catLaw,h]
  rfl

theorem finishTape (d : Input) (g : CNF d.n) (h : d.source = unpack g) :
    Emit.encode (gatesFor d) (record d).value =
      outputBits (record d).value (tape (lastGates d g) (readyTape d g)) := by
  rw [Replay.continuation,remaining d g h,tapeJoin]
  rfl

theorem freshBound (d : Input) (g : CNF d.n) (h : Resolve.Legal (req d g) (tapeAt d)) :
    nextKey d g ≤ (readyTape d g).length := by
  have l := Cross.keepKeys (checkM (consts d.extra) (prog d).value (unpack g))
    (checkLog _ _ _) (i:=(prog d).next) h.prior
  rw [readyTape,Resolve.records,tapeJoin]
  exact Nat.le_trans l (Nat.le_trans (Nat.le_add_right _ _) (Cross.rowTape _ _))
#print axioms remaining
#print axioms finishTape
#print axioms freshBound
end SatReview.Gen.Hist.VM.Inspect
