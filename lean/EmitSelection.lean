import EmitWords
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
def coupleLog (s : Bool) (a b : Aux) : Logged (couple s a b) := by
  unfold couple
  apply seqLog (majLog _ _ _ _)
  intro z
  cases s
  · exact unitLog _
  · exact seqLog (emitLog _ _ _) (fun _ => seqLog (emitLog _ _ _) (fun _ => unitLog _))

def levelLog (s : Bool) : ∀ xs, Logged (level s xs)
  | [] => unitLog _
  | [_] => unitLog _
  | a::b::xs => seqLog (coupleLog s a b) (fun _ => seqLog (levelLog s xs) (fun _ => unitLog _))

def treeLog (r : Nat) (s : Bool) (xs : Signals) : Logged (tree r s xs) := by
  unfold tree
  apply seqLog
  · apply resetLog
    apply stepLog
    exact fun _ => levelLog s
  · exact fun _ => unitLog _

def selectionLog (r : Nat) (data : List Nat) : Logged (selection r data) := by
  have col (xs : Signals) (f : Nat → Nat) (j : Nat) : Logged (column r xs f j) := treeLog _ _ _
  unfold selection
  apply seqLog
  · exact eachLog (fun _ => specialLog) _
  intro xs
  apply seqLog (treeLog r true xs)
  intro u
  apply seqLog (emitLog _ _ _)
  intro _
  apply seqLog (emitLog _ _ _)
  intro _
  apply seqLog (eachLog (col _ _) _)
  intro _
  exact seqLog (eachLog (col _ _) _) (fun _ => unitLog _)

def lookupLog (p : Constants) (r : Nat) (xs : Bus) (data : List Nat) :
    Logged (Gen.lookup p r xs data) := by
  unfold Gen.lookup Gen.after
  apply resetLog
  apply seqLog (selectionLog _ _)
  intro io
  apply seqLog
  · apply stepLog
    exact fun _ _ => seqLog (linkLog _ _) (fun _ => seqLog (dataLog _) (fun _ => unitLog _))
  · exact fun _ => unitLog _

def historyLog (p : Constants) (w r : Nat) (ms : List MapData) (xs : Bus) :
    Logged (Gen.history p w r ms xs) := by
  unfold Gen.history
  apply stepLog
  intro j a
  unfold Gen.restore
  exact seqLog (divideLog _ _ _ _) (fun _ => seqLog (lookupLog _ _ _ _) (fun _ => tailLog _ _ _ _ _ _))

theorem coupled (s : Bool) (a b : Aux) (i : Nat) :
    (coupleLog s a b i).gates.length = if s then 3 else 1 := by cases s <;> rfl
theorem historyTrace (p : Constants) (w r : Nat) (ms : List MapData) (xs : Bus) (i : Nat) :
    expand (historyLog p w r ms xs i).gates = (Gen.history p w r ms xs i).rows :=
  (historyLog p w r ms xs i).agrees
#print axioms coupled
#print axioms historyTrace
end SatReview.Gen.Hist.VM.Emit
