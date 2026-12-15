import EmitSelection
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
def andLog (p : Build Aux 0) (h : Logged p) :
    ∀ xs : Signals, Logged (xs.foldl (fun (a : Build Aux 0) y => seqB a fun z => majority z y (inv root)) p)
  | [] => h
  | _::xs => andLog _ (seqLog h (fun _ => majLog _ _ _ _)) xs

def indicatorLog (xs : Signals) : Logged (indicator xs) := by
  cases xs with
  | nil => exact unitLog _
  | cons a xs => exact andLog _ (unitLog a) xs

def writeLog (xs : Signals) (a : Aux) (row : Bits) : Logged (writeRow xs a row) := by
  unfold writeRow
  apply forLog
  exact fun _ => seqLog (emitLog _ _ _) (fun _ => emitLog _ _ _)

def fixedLog (xs : Signals) (b : Gen.Block) : Logged (fixedTable xs b) := by
  unfold fixedTable
  apply seqLog
  · exact eachLog (fun _ => specialLog) _
  intro out
  apply seqLog
  · apply forLog
    exact fun _ => seqLog (indicatorLog _) (fun _ => writeLog _ _ _)
  · exact fun _ => unitLog _

def timesLog (x y : Aux) : Logged (timesRel x y) := by
  unfold timesRel
  repeat
    apply seqLog (majLog _ _ _ _)
    intro w
  exact majLog _ _ _ _

def pairsLog {f : Aux → Aux → Build Aux 0} (h : ∀ x y, Logged (f x y))
    (xs ys : Signals) : Logged (pairsOf f xs ys) :=
  seqLog (eachLog (fun x => eachLog (h x) ys) xs) (fun _ => unitLog _)

def axisLog (xs : Signals) : ∀ b, Logged (axisRun xs b)
  | [] => unitLog _
  | a::bs => by
    rw [axisRun]
    apply seqLog (fixedLog _ _)
    intro u
    cases h : bs.isEmpty with
    | true => exact unitLog _
    | false => exact seqLog (axisLog (xs.drop a.width) bs) (fun _ => pairsLog timesLog _ _)

def terminalsLog (xs : Signals) : ∀ b, Logged (terminals xs b)
  | [] => unitLog _
  | (a,b)::bs => by
    rw [terminals]
    apply seqLog (axisLog _ _)
    intro u
    apply seqLog (axisLog _ _)
    intro v
    apply seqLog
    · apply pairsLog
      exact fun _ _ => majLog _ _ _ true
    · exact fun _ => seqLog (terminalsLog (xs.drop (bitsUsed a + bitsUsed b)) bs) (fun _ => unitLog _)

def scoringLog (xs : Bus) (r : Nat) (ps : Pairs) : Logged (scoring xs r ps) := by
  unfold scoring
  apply seqLog
  · apply stepLog
    exact fun _ _ => seqLog (convertLog _) (fun _ => unitLog _)
  · exact fun _ => terminalsLog _ _

theorem timesCount (x y : Aux) (i : Nat) : (timesLog x y i).gates.length = 4 := rfl
theorem terminalsTrace (xs : Signals) (ps : Pairs) (i : Nat) :
    expand (terminalsLog xs ps i).gates = (terminals xs ps i).rows :=
  (terminalsLog xs ps i).agrees
#print axioms timesCount
#print axioms terminalsTrace
end SatReview.Gen.Hist.VM.Emit
