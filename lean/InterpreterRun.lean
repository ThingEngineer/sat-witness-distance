import InterpreterStep
namespace SatReview.Gen.Hist.VM
open Names
variable {P : Listing} {out : Ports} {p : Nat} {ops : Code}

theorem stopLink {q : Nat} {v : Bool} {a : Nat → Nat} (h : At P q (dispatch a out q (.stop v)))
    (b : Bool) (t : Bits) (r : Bank) :
    Route P ⟨q,(b::t)::r⟩ 1 ⟨out.exit v,t::r⟩ := by
  cases b <;> exact take0 (e:=out.fault) (z:=out.exit v) (o:=out.exit v) h _ _

theorem emptyLink {q : Nat} {a : Nat → Nat} {op : Op}
    (h : At P q (dispatch a out q op)) (r : Bank) :
    Route P ⟨q,[]::r⟩ 1 ⟨out.fault,[]::r⟩ := by
  cases op <;> exact take0 h _ _

def simulate (ops : Code) (p : Nat) (out : Ports) (s : State) (b : Bits) (r : Bank) :=
  stored (pointer ops p out.fault) s b r

theorem interpreterRun (l : Placed P p (interpreter ops p out)) (s : State) (b : Bits) (r : Bank) :
    ∃ u, Route P (simulate ops p out s b r) (2*b.length+1) u ∧
      Returns out r (execute ops b.length s b) u := by
  induction b generalizing s with
  | nil =>
    rw [List.length_nil,execute]
    unfold simulate stored pointer
    cases e : ops.get? s.pc with
    | none => exact ⟨_,(Route.stay _).weaken (Nat.zero_le _),Returns.fault _ _ _⟩
    | some op =>
      have h := locateOp (i:=s.pc) (op:=op) l e
      exact ⟨_,emptyLink h.left _,Returns.fault _ _ _⟩
  | cons b t ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*t.length) 2,Nat.add_assoc,execute]
    unfold simulate stored pointer
    cases e : ops.get? s.pc with
    | none => exact ⟨_,(Route.stay _).weaken (Nat.zero_le _),Returns.fault _ _ _⟩
    | some op =>
      have h := locateOp (i:=s.pc) (op:=op) l e
      cases op with
      | stop v =>
        exact ⟨_,(stopLink h.left b t _).weaken (Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_right _ _)),
          Returns.exit _ _ _ _⟩
      | push d v j =>
        cases ih (nextState s b (.push d v j)) with
        | intro u z => exact ⟨u,(doPush h.left h.right s b t r).join z.left,z.right⟩
      | pop d empty z o =>
        cases ih (nextState s b (.pop d empty z o)) with
        | intro u w => exact ⟨u,(doPop h.left h.right s b t r).join w.left,w.right⟩
      | toss z o =>
        cases ih (nextState s b (.toss z o)) with
        | intro u w => exact ⟨u,(doToss h.left s b t r).join w.left,w.right⟩
#print axioms stopLink
#print axioms emptyLink
#print axioms interpreterRun
end SatReview.Gen.Hist.VM
