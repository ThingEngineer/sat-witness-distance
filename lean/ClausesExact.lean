import ClausesStart
namespace SatReview.Gen.Hist.VM.Clauses
open Names Iso SatReview.Gen.Hist.VM.Tableau
def forbid (c : Code) (t i : Nat) : Rows :=
  if success c i then [] else [.ban (.ctrl t i)]
def finish (c : Code) (t : Nat) := batch (forbid c t) (c.length+1)
def rows (p : Spec) (x : Bits) := start p x ++
  (batch (update p.code (cells p x)) (p.time.bound x.length) ++
    finish p.code (p.time.bound x.length))

theorem forbidOk (m : Marks) (c : Code) (t i : Nat) :
    allRows m (forbid c t i) ↔ (m.ctrl t i → success c i = true) := by
  unfold forbid
  cases success c i with
  | false =>
    constructor
    · intro h a
      exact False.elim (h.left a)
    intro h
    exact ⟨fun a => Bool.noConfusion (h a),True.intro⟩
  | true => exact ⟨fun _ _ => rfl,fun _ => True.intro⟩

theorem exactRows (m : Marks) (p : Spec) (x : Bits) :
    allRows m (rows p x) ↔ Valid p x m := by
  unfold rows finish
  apply Iff.trans (cat m _ _)
  constructor
  · intro h
    have u := (cat m _ _).mp h.right
    exact ⟨(startOk _ _ _).mp h.left,
      fun t l => (updateOk _ _ _ _).mp ((every m _ _).mp u.left t l),
      fun i l => (forbidOk _ _ _ _).mp ((every m _ _).mp u.right i (Nat.succ_le_succ l))⟩
  intro h
  exact ⟨(startOk _ _ _).mpr h.start,(cat m _ _).mpr
    ⟨(every m _ _).mpr (fun t l => (updateOk _ _ _ _).mpr (h.steps t l)),
      (every m _ _).mpr (fun i l => (forbidOk _ _ _ _).mpr
        (h.finish i (Nat.le_of_succ_le_succ l)))⟩⟩

theorem equivalent (p : Spec) (x : Bits) :
    language p x ↔ ∃ m : Marks, allRows m (rows p x) := by
  apply Iff.trans (exactTable p x)
  constructor
  · intro h
    cases h with
    | intro m a => exact ⟨m,(exactRows _ _ _).mpr a⟩
  intro h
  cases h with
  | intro m a => exact ⟨m,(exactRows _ _ _).mp a⟩
#print axioms forbidOk
#print axioms exactRows
#print axioms equivalent
end SatReview.Gen.Hist.VM.Clauses
