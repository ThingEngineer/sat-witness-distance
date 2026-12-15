import KnowledgeRaw
namespace SatReview.Gen.Hist.VM.Knowledge
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {c i j k : Nat} {a : Env} {es fs gs : Table}
def pair (x y : Aux) : Gates := [.raw (inv x) (inv Gen.root) y,.raw x Gen.root (inv y)]
theorem pairOk (x y : Aux) (hx : Known a es x.id) (hz : Known a es 0)
    (l : c ≤ y.id) (v : correct a (pair x y)) :
    let fs := Knowledge.run (pair x y) es
    Ext a c es fs ∧ (active a x = true → Known a fs y.id) := by
  let g : Gates := [.raw (inv x) (inv Gen.root) y]
  let h : Gates := [.raw x Gen.root (inv y)]
  have t := (Knowledge.split a g h).mp v
  have p := raw (inv x) (inv Gen.root) y hx hz l t.left
  have q := raw x Gen.root (inv y) (p.left.keep _ hx) (p.left.keep _ hz) l t.right
  show Ext a c es (Knowledge.run (g++h) es) ∧
    (active a x = true → Known a (Knowledge.run (g++h) es) y.id)
  rw [Knowledge.join]
  refine ⟨p.left.join q.left,?_⟩
  intro u
  unfold active at u
  cases e : av a x <;> cases f : av a Gen.root <;> rw [e,f] at u
  · exact q.right e f
  · cases u
  · cases u
  · exact q.left.keep _ (p.right (by rw [invVal,e]; rfl) (by rw [invVal,f]; rfl))
#print axioms pairOk
end SatReview.Gen.Hist.VM.Knowledge
