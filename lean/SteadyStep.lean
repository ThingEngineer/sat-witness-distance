import SteadyBranch
namespace SatReview.Gen.Hist.VM.Steady
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def advanceIf (p : Rule) (a : Answers) (d : Input) :=
  if threshold d ≤ d.limit then advance p a d else d
theorem last (p : Rule) (a : Answers) (d : Input) (k : Nat) :
    drive p a (k+1) d = advanceIf p a (drive p a k d) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    cases Nat.lt_or_ge d.limit (threshold d) with
    | inl h =>
      have n := Nat.not_le_of_gt h
      rw [drive,if_neg n,drive,if_neg n,advanceIf,if_neg n]
    | inr h =>
      have a1 : drive p a (k+1) d = drive p a k (advance p a d) := by rw [drive,if_pos h]
      rw [drive,if_pos h,a1,ih]
variable {α : Exponent} {n : Nat} (P : Fitted.Plan α) (m : Program) (g : CNF n) (v : HistoryState) (r : Bank)

def machine := Flow.join guard (choice (cycle P m))
def tick := if flag P g v then Retain.next P m g v else v
theorem step (w : Width g) (h : Fitted.reached P g (classAnswer m) v) :
    Executes (machine P m) (bank P g v r) (bank P g (tick P m g v) r) := by
  apply Flow.link (guardOk P g v r)
  unfold tick
  cases e : flag P g v with
  | false => exact skip _ _
  | true =>
    have l : Retain.active P g v := (Guarded.criterion _ _).mp e
    exact branch (active P m g v r w h l)
theorem tickEq :
    Fitted.stage P g (tick P m g v) =
      advanceIf (Fitted.policy P g) (classAnswer m) (Fitted.stage P g v) := by
  have e : flag P g v = true ↔ threshold (Fitted.stage P g v) ≤ (Fitted.stage P g v).limit :=
    Guarded.criterion _ _
  unfold tick advanceIf
  cases Nat.lt_or_ge (Fitted.stage P g v).limit (threshold (Fitted.stage P g v)) with
  | inl l => rw [if_neg (fun t => Nat.not_le_of_gt l (e.mp t)),if_neg (Nat.not_le_of_gt l)]
  | inr l => rw [if_pos (e.mpr l),if_pos l]; rfl
#print axioms last
#print axioms step
#print axioms tickEq
end SatReview.Gen.Hist.VM.Steady
