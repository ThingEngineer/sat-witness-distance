import KnowledgeRead
namespace SatReview.Gen.Hist.VM.Knowledge
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {c i j k : Nat} {a : Env} {es fs gs : Table}
def convertedBits (a : Env) (k : Nat) := serialize k (fun j => a (j+1))
theorem convertAll {e : Nat} (k : Nat) (l : k ≤ e)
    (h : correct a (Signal.records e c k)) (t : Bits) :
    ∃ es, Circuit.evaluate (Signal.records e c k) (Circuit.seed (a 0))
      (convertedBits a k ++ t) = (es,t) ∧ Span a c c (c+k) (Circuit.seed (a 0)) es := by
  induction k generalizing t with
  | zero => exact ⟨_,rfl,Span.refl _ _ _ _⟩
  | succ k ih =>
    rw [Signal.grows c l] at h
    have u := (split _ _ _).mp h
    cases ih (Nat.le_of_succ_le l) u.left (a (k+1)::t) with
    | intro es z =>
      have v := digitOk a c (c+k) (k+1) es t (z.right.ext.low (Knowledge.start a c)) u.right
      refine ⟨assign a es (c+k),?_,z.right.join (Knowledge.next a es (Nat.le_add_right _ _))⟩
      rw [Signal.grows c l,Circuit.append,convertedBits,snoc]
      have e := z.left
      unfold convertedBits at e
      rw [e]
      exact v
theorem merge (d : Input) :
    Forward.gates d = Signal.records d.extra (cutoff d) (d.r-1) ++ Signal.rest d := rfl
theorem agrees (d : Input) (o : LayoutOK d) (t : Nat) :
    correct (scoreEnv d t) (Forward.gates d) := by
  have v := (evalValid o.axis t).right
  unfold correct Forward.gates
  rw [(scoringLog (rankBus d.extra) d.r d.axes (cutoff d)).agrees]
  exact v
#print axioms convertAll
#print axioms merge
#print axioms agrees
end SatReview.Gen.Hist.VM.Knowledge
