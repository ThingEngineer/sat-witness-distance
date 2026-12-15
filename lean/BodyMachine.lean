import BodySyntax
namespace SatReview.Gen.Hist.VM
open Names
theorem bodyEnd (w x : Bits) :
    Judges (mainState w (false::x)) (allowance (false::x) 6) (goodBody w (false::x)) := by
  have e := (take1 pc19 w (false::x) [[],[],[]]).join (take1 pc20 w x [[],[],[]])
  cases x with
  | nil =>
    exact ⟨true,(Solves.lead e (Solves.halt pc10 (fun _ _ => rfl))).weaken (localCost _ (by decide)),
      ⟨fun _ => emptyBody.mpr rfl,fun _ => rfl⟩⟩
  | cons b t =>
    have bad : goodBody w (false::b::t) → False := by
      intro h
      have p := emptyBody.mp h
      cases p
    cases b <;> exact reject e (localCost _ (by decide)) bad

theorem clauseStart (w x : Bits) :
    Route satCode (mainState w (true::x)) 4 (clauseState w x false 3) :=
  (((take1 pc19 w (true::x) [[],[],[]]).join (put4 pc21 w x [] [] [])).join
    (put4 pc22 w x [] [] (tally 1))).join (put4 pc23 w x [] [] (tally 2))

theorem bodyRun (w x : Bits) (n : Nat) (h : x.length ≤ n) :
    Judges (mainState w x) (allowance x 6) (goodBody w x) := by
  induction n generalizing x with
  | zero =>
    cases x with
    | nil => exact reject (take1 pc19 w [] [[],[],[]]) (localCost _ (by decide)) noBody
    | cons => exact False.elim (Nat.not_succ_le_zero _ h)
  | succ n ih =>
    cases x with
    | nil => exact reject (take1 pc19 w [] [[],[],[]]) (localCost _ (by decide)) noBody
    | cons b x =>
      cases b with
      | false => exact bodyEnd w x
      | true =>
        have z := clauseRun w x false 3 (Nat.le_refl _)
          (fun t e => ih t (Nat.le_trans e (Nat.le_of_succ_le_succ h)))
        exact (z.before (clauseStart w x) (spend x true 6 (d:=6) (by decide))).iff consBody.symm
#print axioms bodyEnd
#print axioms clauseStart
#print axioms bodyRun
end SatReview.Gen.Hist.VM
