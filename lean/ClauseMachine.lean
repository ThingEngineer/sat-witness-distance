import ClauseSyntax
namespace SatReview.Gen.Hist.VM
open Names
def mainState (w x : Bits) : Config := ⟨19,[w,x,[],[],[]]⟩
def clauseState (w x : Bits) (v : Bool) (k : Nat) := scanState 24 w x [] v (tally k)

theorem clearSlots (w x : Bits) (k : Nat) :
    Route satCode ⟨26,[w,x,[],[],tally k]⟩ (k+1) (mainState w x) := by
  induction k with
  | zero => exact take4 pc26 w x [] [] []
  | succ k ih =>
    rw [Nat.add_comm (Nat.succ k) 1]
    exact (take4 pc26 w x [] [] (tally (k+1))).join ih

theorem finishClause (w x : Bits) (v : Bool) (k : Nat) (l : k ≤ 3)
    (u : Judges (mainState w x) (allowance x 6) (goodBody w x)) :
    Judges (clauseState w (false::x) v k) (allowance (false::x) 12) (goodClause w (false::x) v k) := by
  have m := (take1 pc24 w (false::x) [[],flag v,tally k]).join (take3 pc25 w x [] (flag v) (tally k))
  cases v with
  | false =>
    exact reject m (localCost _ (by decide)) (fun h => Bool.noConfusion (endClause.mp h).left)
  | true =>
    have z := u.before (m.join (clearSlots w x k))
      (Nat.le_trans (spendFront x false 6 (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ l) 2) (by decide)))
        (Nat.add_le_add_left (by decide : 6 ≤ 12) _))
    exact z.iff ⟨fun h => endClause.mpr ⟨rfl,h⟩,fun h => (endClause.mp h).right⟩

theorem clauseRun (w x : Bits) (v : Bool) (k : Nat) (l : k ≤ 3)
    (cont : ∀ t : Bits, t.length ≤ x.length → Judges (mainState w t) (allowance t 6) (goodBody w t)) :
    Judges (clauseState w x v k) (allowance x 12) (goodClause w x v k) := by
  induction k generalizing x v with
  | zero =>
    cases x with
    | nil => exact reject (take1 pc24 w [] [[],flag v,tally 0]) (localCost _ (by decide)) noClause
    | cons b x =>
      cases b with
      | false => exact finishClause w x v 0 l (cont x (Nat.le_succ _))
      | true =>
        have a := (take1 pc24 w (true::x) [[],flag v,tally 0]).join
          (take4 pc27 w x [] (flag v) (tally 0))
        exact reject a (localCost _ (by decide)) tooWide
  | succ k ih =>
    cases x with
    | nil => exact reject (take1 pc24 w [] [[],flag v,tally (k+1)]) (localCost _ (by decide)) noClause
    | cons b x =>
      cases b with
      | false => exact finishClause w x v (k+1) l (cont x (Nat.le_succ _))
      | true =>
        have a := (take1 pc24 w (true::x) [[],flag v,tally (k+1)]).join
          (take4 pc27 w x [] (flag v) (tally (k+1)))
        have j := literalRun w x [] v (tally k) (fun h t => goodClause w t (v || h) k) 13 (by decide)
          (fun h t e =>
            (ih t (v || h) (Nat.le_trans (Nat.le_succ _) l)
              (fun u d => cont u (Nat.le_trans (Nat.le_trans d e) (Nat.le_succ _)))).before
              (take2 pc39 w t [] [flag (v || h),tally k]) (spendTail t 12 1))
        exact (j.before a (spend x true 12 (d:=1) (by decide))).iff consClause.symm
#print axioms clearSlots
#print axioms finishClause
#print axioms clauseRun
end SatReview.Gen.Hist.VM
