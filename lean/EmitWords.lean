import EmitAtoms
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
def fullLog (x y c : Wire) : Logged (full x y c) := by
  unfold full
  repeat
    apply seqLog (logicLog _ _ _)
    intro w
  exact unitLog _

def muxLog (c x y : Wire) : Logged (muxBit c x y) := by
  unfold muxBit
  exact seqLog (logicLog _ _ _) (fun _ => seqLog (logicLog _ _ _) (fun _ => logicLog _ _ _))

def plusLog (p : Constants) (w : Nat) (x y : Bus) (s : Bool) :
    Logged (plus p w x y s) := by
  unfold plus
  apply seqLog
  · apply stepLog
    intro j v
    unfold adderStep
    exact seqLog (fullLog _ _ _) (fun _ => unitLog _)
  · exact fun _ => unitLog _

def chooseLog (p : Constants) (w : Nat) (c : Wire) (x y : Bus) :
    Logged (Gen.choose p w c x y) := by
  unfold Gen.choose
  apply seqLog
  · apply stepLog
    exact fun _ _ => seqLog (muxLog _ _ _) (fun _ => unitLog _)
  · exact fun _ => unitLog _

def divideLog (p : Constants) (w b : Nat) (x : Bus) : Logged (divide p w b x) := by
  unfold divide
  apply stepLog
  intro j qr
  unfold divStep
  apply resetLog
  exact seqLog (plusLog _ _ _ _ _) (fun _ => seqLog (chooseLog _ _ _ _ _) (fun _ => unitLog _))

def tailLog (p : Constants) (w a b : Nat) (x y : Bus) : Logged (tailSelect p w a b x y) := by
  unfold tailSelect
  apply resetLog
  exact seqLog (plusLog _ _ _ _ _) (fun _ => seqLog (plusLog _ _ _ _ _) (fun _ => chooseLog _ _ _ _ _))

def checkLog (p : Constants) (x : Bus) (f : Source) : Logged (checkSource p x f) := by
  unfold checkSource
  apply stepLog
  intro j a
  unfold clauseStep
  exact seqLog (logicLog _ _ _) (fun _ => seqLog (logicLog _ _ _) (fun _ => logicLog _ _ _))

theorem fullCount (x y c : Wire) (i : Nat) : (fullLog x y c i).gates.length = 5 := rfl
theorem muxCount (x y c : Wire) (i : Nat) : (muxLog c x y i).gates.length = 3 := rfl
#print axioms fullCount
#print axioms muxCount
end SatReview.Gen.Hist.VM.Emit
