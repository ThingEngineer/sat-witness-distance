import LiteralMachine
namespace SatReview.Gen.Hist.VM
open Names
def goodBody (w x : Bits) :=
  ∃ g : CNF w.length, x = putList (putList putLit) g [] ∧ Width g ∧ Accept g (readBit w)

def goodClause (w x : Bits) (v : Bool) (k : Nat) :=
  ∃ (c : Clause w.length) (t : Bits), x = putList putLit c t ∧ c.length ≤ k ∧
    (v || clauseEval (readBit w) c) = true ∧ goodBody w t

variable {w x : Bits} {v : Bool} {k : Nat}

theorem noClause : goodClause w [] v k → False := by
  intro h
  cases h with
  | intro c u =>
    cases u with
    | intro t e => cases c <;> cases e.left

theorem endClause : goodClause w (false::x) v k ↔ v = true ∧ goodBody w x := by
  constructor
  · intro h
    cases h with
    | intro c u =>
      cases u with
      | intro t e =>
        cases c with
        | cons => cases e.left
        | nil =>
          have a := e.right.right.left
          rw [(List.cons.inj e.left).right]
          cases v with
          | true => exact ⟨rfl,e.right.right.right⟩
          | false => cases a
  · intro h
    rw [h.left]
    exact ⟨[],x,rfl,Nat.zero_le _,rfl,h.right⟩

theorem tooWide : goodClause w (true::x) v 0 → False := by
  intro h
  cases h with
  | intro c u =>
    cases u with
    | intro t e =>
      cases c with
      | nil => cases e.left
      | cons l ls => exact Nat.not_succ_le_zero _ e.right.left

theorem consClause : goodClause w (true::x) v (k+1) ↔
    litTest w x (fun h t => goodClause w t (v || h) k) := by
  have assoc (p q r : Bool) : (p || (q || r)) = ((p || q) || r) := by cases p <;> rfl
  constructor
  · intro h
    cases h with
    | intro c u =>
      cases u with
      | intro t e =>
        cases c with
        | nil => cases e.left
        | cons l ls =>
          have a := e.right.right.left
          rw [clauseEval,assoc] at a
          exact ⟨l,putList putLit ls t,(List.cons.inj e.left).right,
            ls,t,rfl,Nat.le_of_succ_le_succ e.right.left,a,e.right.right.right⟩
  · intro h
    cases h with
    | intro l u =>
      cases u with
      | intro y e =>
        cases e.right with
        | intro c z =>
          cases z with
          | intro t r =>
            refine ⟨l::c,t,?_,Nat.succ_le_succ r.right.left,?_,r.right.right.right⟩
            · rw [e.left,r.left]; rfl
            · rw [clauseEval,assoc]; exact r.right.right.left
#print axioms noClause
#print axioms endClause
#print axioms tooWide
#print axioms consClause
end SatReview.Gen.Hist.VM
