import ClauseMachine
namespace SatReview.Gen.Hist.VM
open Names
variable {w x : Bits}

theorem noBody : goodBody w [] → False := by
  intro h
  cases h with
  | intro g u => cases g <;> cases u.left

theorem emptyBody : goodBody w (false::x) ↔ x = [] := by
  constructor
  · intro h
    cases h with
    | intro g u =>
      cases g with
      | nil => exact (List.cons.inj u.left).right
      | cons => cases u.left
  · intro e
    rw [e]
    exact ⟨[],rfl,fun _ h => (by cases h),rfl⟩

theorem consBody : goodBody w (true::x) ↔ goodClause w x false 3 := by
  constructor
  · intro h
    cases h with
    | intro g u =>
      cases g with
      | nil => cases u.left
      | cons c cs =>
        have p := u.right.right
        unfold Accept at p
        rw [eval] at p
        cases a : clauseEval (readBit w) c with
        | false => rw [a] at p; cases p
        | true =>
          rw [a] at p
          exact ⟨c,putList (putList putLit) cs [],(List.cons.inj u.left).right,
            u.right.left c (List.Mem.head _),a,cs,rfl,
            fun d l => u.right.left d (List.Mem.tail c l),p⟩
  · intro h
    cases h with
    | intro c u =>
      cases u with
      | intro t z =>
        cases z.right.right.right with
        | intro cs e =>
          refine ⟨c::cs,?_,?_,?_⟩
          · rw [z.left,e.left]; rfl
          · intro d l
            cases l with
            | head => exact z.right.left
            | tail _ a => exact e.right.left d a
          · have p : clauseEval (readBit w) c = true := z.right.right.left
            unfold Accept
            rw [eval,p]
            exact e.right.right
#print axioms noBody
#print axioms emptyBody
#print axioms consBody
end SatReview.Gen.Hist.VM
