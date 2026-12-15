import KnowledgeAddress
namespace SatReview.Gen.Hist.VM.Knowledge
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem empty (t : Bits) : t++[] = t := by
  induction t with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih
theorem less (d : Input) (o : LayoutOK d) : d.r-1 ≤ d.extra := by
  have l : d.r-1+1 = d.r := (Nat.add_comm _ _).trans (widthSplit o.pos)
  exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq l) o.fits)
theorem root (d : Input) (o : LayoutOK d) (t : Nat) : scoreEnv d t 0 = digit t 0 :=
  (evalValid o.axis t).left 0 (rankScope d).right
theorem addressReady (d : Input) (o : LayoutOK d) (t : Nat) :
    let a := scoreEnv d t
    let c := cutoff d
    let j := (converted d).next
    ∃ es, Circuit.evaluated d t = Circuit.evaluate (Signal.rest d) es [] ∧
      Low a c es ∧ knows a es (addressBus d) ∧ Span a c c j (Circuit.seed (a 0)) es ∧
      correct a (Signal.rest d) := by
  have e := agrees d o t
  rw [merge] at e
  have p := (Knowledge.split _ _ _).mp e
  cases convertAll (d.r-1) (less d o) p.left [] with
  | intro es u =>
    have v := u.left
    rw [empty,sameBits d o t,Knowledge.root d o t] at v
    have j : (converted d).next = cutoff d+(d.r-1) := Signal.cursor _ _ _
    refine ⟨es,?_,u.right.ext.low (Knowledge.start _ _),bus d u.right,?_,p.right⟩
    · rw [Circuit.evaluated,Circuit.outcome,merge,Circuit.append,v]
    · rw [j]; exact u.right
#print axioms empty
#print axioms less
#print axioms root
#print axioms addressReady
end SatReview.Gen.Hist.VM.Knowledge
