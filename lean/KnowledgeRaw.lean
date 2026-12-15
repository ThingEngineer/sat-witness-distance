import KnowledgeIndicator
namespace SatReview.Gen.Hist.VM.Knowledge
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {c i j k : Nat} {a : Env} {es fs gs : Table}
theorem rawEq (x y z : Aux) (hx : Known a es x.id) (hy : Known a es y.id)
    (v : correct a [.raw x y z]) :
    Knowledge.run [.raw x y z] es =
      if av a x || av a y then es else assign a es z.id := by
  have p : (av a x || av a y || av a z) = true := (single v).left
  show Circuit.force (Circuit.read es (liftA x)) (Circuit.read es (liftA y)) z.pos (outKey z) es = _
  rw [Knowledge.read x hx,Knowledge.read y hy,Circuit.force]
  cases e : av a x || av a y with
  | true => rfl
  | false =>
    rw [e] at p
    have f : (a z.id == z.pos) = true := p
    have g : z.pos = a z.id := by
      cases s : z.pos <;> cases t : a z.id <;> rw [s,t] at f <;> first | rfl | cases f
    exact congrArg (fun b => Circuit.write (keyAt z.id) b es) g
theorem raw (x y z : Aux) (hx : Known a es x.id) (hy : Known a es y.id)
    (l : c ≤ z.id) (v : correct a [.raw x y z]) :
    let fs := Knowledge.run [.raw x y z] es
    Ext a c es fs ∧ (av a x = false → av a y = false → Known a fs z.id) := by
  dsimp only
  rw [rawEq x y z hx hy v]
  constructor
  · cases av a x || av a y
    · exact save _ _ l
    · exact Ext.refl _ _ _
  · intro u t
    rw [u,t]
    exact assigned _ _ _
#print axioms rawEq
#print axioms raw
end SatReview.Gen.Hist.VM.Knowledge
