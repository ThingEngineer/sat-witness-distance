import TableauChoice
namespace SatReview.Gen.Hist.VM.Tableau
open Names Iso
structure Initial (p : Spec) (x : Bits) (m : Marks) : Prop where
  entry : m.ctrl 0 (pc p.code 0)
  right : ∀ i, i ≤ cells p x → m.tape 0 true i none
  left : ∀ i, i < (stem x).length → m.tape 0 false i ((stem x).get? i)
  choice : Choices (m.tape 0 false) (stem x).length (p.limit.bound x.length)
  rest : ∀ k, k ≤ p.time.bound x.length →
    m.tape 0 false ((stem x).length+p.limit.bound x.length+k) none

theorem extract {p : Spec} {x : Bits} {m : Marks} (h : Initial p x m) :
    ∃ w : Bits, w.length ≤ p.limit.bound x.length ∧
      Contains p.code (cells p x) 0 m (beginState x w) := by
  cases choose h.choice with
  | intro w u =>
    refine ⟨w,u.left,h.entry,?_⟩
    intro d i l
    cases d with
    | true =>
      have e : (stack (beginState x w) true).get? i = none := outside [] _ (Nat.zero_le _)
      rw [e]
      exact h.right i l
    | false =>
      show m.tape 0 false i ((paired x w).get? i)
      rw [joinStem]
      cases Nat.lt_or_ge i (stem x).length with
      | inl a => rw [prefixAt _ _ _ a]; exact h.left i a
      | inr a =>
        cases Nat.le.dest a with
        | intro k e =>
          rw [← e,suffixAt]
          cases Nat.lt_or_ge k (p.limit.bound x.length) with
          | inl b => exact u.right _ b
          | inr b =>
            rw [outside w k (Nat.le_trans u.left b)]
            cases Nat.le.dest b with
            | intro j v =>
              rw [← v,← Nat.add_assoc]
              apply h.rest
              unfold cells at l
              rw [← e,← v,← Nat.add_assoc] at l
              exact Hist.plusCancel l

theorem emptyAfter (x : Bits) (i : Nat) (e : x.get? i = none) : x.get? (i+1) = none := by
  induction x generalizing i with
  | nil => rfl
  | cons v x ih =>
    cases i with
    | zero => cases e
    | succ i => exact ih i e

theorem initialOk (p : Spec) (x w : Bits) (l : w.length ≤ p.limit.bound x.length) :
    Initial p x (honest p.code (trace p x w)) := by
  constructor
  · exact rfl
  · intro i _
    exact outside [] _ (Nat.zero_le _)
  · intro i h
    show (paired x w).get? i = _
    rw [joinStem,prefixAt _ _ _ h]
  · constructor
    · intro k _
      generalize e : (paired x w).get? ((stem x).length+k) = a
      cases a with
      | none => exact Or.inl e
      | some v => cases v with
        | false => exact Or.inr (Or.inl e)
        | true => exact Or.inr (Or.inr e)
    intro k _ h
    exact emptyAfter (paired x w) _ h
  intro k _
  apply outside (paired x w)
  rw [joinStem,lenCat]
  exact Nat.le_trans (Nat.add_le_add_left l _) (Nat.le_add_right _ _)
#print axioms extract
#print axioms emptyAfter
#print axioms initialOk
end SatReview.Gen.Hist.VM.Tableau
