import SATJudgment
namespace SatReview.Gen.Hist.VM
open Names
variable {R : Bool → Bits → Prop} {w x : Bits} {a : Bool}

theorem noIndex : litTest [] x R → False := by
  intro h
  cases h with
  | intro l _ => exact Nat.not_lt_zero _ l.idx.isLt

theorem noLiteral : litTest w [] R → False := by
  intro h
  cases h with
  | intro l u =>
    cases u with
    | intro t v =>
      have e := v.left
      unfold putLit at e
      cases h : l.idx.val <;> rw [h] at e <;> cases e

theorem nextIndex : litTest (a::w) (true::x) R ↔ litTest w x R := by
  constructor
  · intro h
    cases h with
    | intro l u =>
      cases u with
      | intro t v =>
        have e := v.left
        have b := v.right
        have p := l.idx.isLt
        unfold putLit at e
        cases h : l.idx.val with
        | zero => rw [h] at e; cases e
        | succ i =>
          rw [h] at e b p
          exact ⟨⟨⟨i,Nat.lt_of_succ_lt_succ p⟩,l.sign⟩,t,(List.cons.inj e).right,b⟩
  · intro h
    cases h with
    | intro l u =>
      cases u with
      | intro t v =>
        exact ⟨⟨⟨l.idx.val+1,Nat.succ_lt_succ l.idx.isLt⟩,l.sign⟩,t,
          congrArg (List.cons true) v.left,v.right⟩

theorem atIndex : litTest (a::w) (false::x) R ↔ ∃ b t, x = b::t ∧ R (a == b) t := by
  constructor
  · intro h
    cases h with
    | intro l u =>
      cases u with
      | intro t v =>
        have e := v.left
        have p := v.right
        unfold putLit at e
        cases h : l.idx.val with
        | zero =>
          rw [h] at e p
          exact ⟨l.sign,t,(List.cons.inj e).right,p⟩
        | succ i => rw [h] at e; cases e
  · intro h
    cases h with
    | intro b u =>
      cases u with
      | intro t v =>
        exact ⟨⟨⟨0,Nat.zero_lt_succ _⟩,b⟩,t,congrArg (List.cons false) v.left,v.right⟩

theorem signTest {b : Bool} : litTest (a::w) (false::b::x) R ↔ R (a == b) x := by
  apply Iff.trans atIndex
  constructor
  · intro h
    cases h with
    | intro d u =>
      cases u with
      | intro t v =>
        have e := List.cons.inj v.left
        rw [e.left,e.right]
        exact v.right
  · exact fun h => ⟨b,x,rfl,h⟩
#print axioms noIndex
#print axioms noLiteral
#print axioms nextIndex
#print axioms atIndex
#print axioms signTest
end SatReview.Gen.Hist.VM
