import StandardTargets
namespace SatReview.Gen.Hist.VM.Standard
open Names Iso Aff TapeTM Measure Resize
variable {D : Domain} (pair : Bool)

theorem lateHard (a : Eventual.Covers D) {x : Cuts.Positive} (l : x.lower Cuts.half)
    (h : Standard.late pair D x) : TMCall.sameRP := by
  apply TMCall.rpClasses.mpr
  apply Eventual.fixed a l
  cases h with
  | intro m w =>
    cases w with
    | intro L e =>
      cases toStacks pair m with
      | intro p z =>
        refine ⟨p,L,?_⟩
        intro n g i u v
        exact Resize.real (z n g) g (e.right n g i u v)

theorem amplify (a : Eventual.Inside D) (h : TMCall.sameRP) : Standard.exponential pair D := by
  cases Eventual.exp a (TMCall.rpClasses.mp h) with
  | intro p w =>
    cases toTapes pair p with
    | intro m z =>
      refine ⟨m,z.left,?_⟩
      intro n g u v
      exact Resize.risk (z.right n g) g (w n g u v)

theorem highIff (a : Eventual.Covers D) (b : Eventual.Inside D) :
    Standard.high pair D ↔ TMCall.sameRP := by
  apply Iff.trans _ ((Eventual.high a b).trans TMCall.rpClasses.symm)
  constructor
  · intro h
    cases h with
    | intro m v =>
      cases toStacks pair m with
      | intro p z =>
        refine ⟨p,?_⟩
        intro d k
        cases v.right d k with
        | intro L e =>
          refine ⟨L,?_⟩
          intro n g i u w
          exact Resize.risk (z n g) g (e n g i u w)
  · intro h
    cases h with
    | intro p v =>
      cases toTapes pair p with
      | intro m z =>
        refine ⟨m,z.left,?_⟩
        intro d k
        cases v d k with
        | intro L e =>
          refine ⟨L,?_⟩
          intro n g i u w
          exact Resize.risk (z.right n g) g (e n g i u w)
#print axioms lateHard
#print axioms amplify
#print axioms highIff
end SatReview.Gen.Hist.VM.Standard
