import StandardInput
namespace SatReview.Gen.Hist.VM.Standard
open Names Iso Aff TapeTM Measure Resize
def deterministic (pair : Bool) (D : Domain) (r : Radius) :=
  ∃ m : TapeTM.Machine, fixedLength m ∧ ∀ n g, D n g → Has g →
    Resize.near r g ((problem pair m g).reply [])
def randomized (pair : Bool) (D : Domain) (p : Cuts.Positive) :=
  ∃ m : TapeTM.Machine, Standard.total m ∧ ∀ n g, D n g → Has g →
    Cuts.meets p (problem pair m g).slots (fun b => Resize.near Half g ((problem pair m g).reply b))
def late (pair : Bool) (D : Domain) (p : Cuts.Positive) :=
  ∃ (m : TapeTM.Machine) (L : Nat), Standard.total m ∧ ∀ n g, L ≤ n → D n g → Has g →
    Cuts.meets p (problem pair m g).slots (fun b => Resize.near Half g ((problem pair m g).reply b))
def high (pair : Bool) (D : Domain) :=
  ∃ m : TapeTM.Machine, Standard.total m ∧ ∀ d : Nat, 0 < d → ∃ L : Nat,
    ∀ n g, L ≤ n → D n g → Has g → Risk d (problem pair m g).slots
      (fun b => Resize.near Half g ((problem pair m g).reply b))
def exponential (pair : Bool) (D : Domain) :=
  ∃ m : TapeTM.Machine, Standard.total m ∧ ∀ n g, D n g → Has g →
    Risk (2^n) (problem pair m g).slots (fun b => Resize.near Half g ((problem pair m g).reply b))

theorem toStacks (pair : Bool) (m : TapeTM.Machine) :
    ∃ p : Program, ∀ n (g : CNF n),
      Resize.Aligned n (problem pair m g) (Measure.machine p (putCNF g [])) :=
  ⟨receive pair m,fun _ g => backward pair m g⟩
theorem toTapes (pair : Bool) (p : Program) :
    ∃ m : TapeTM.Machine, Standard.total m ∧ ∀ n (g : CNF n),
      Resize.Aligned n (Measure.machine p (putCNF g [])) (problem pair m g) :=
  ⟨Standard.send pair p,sized pair p,fun _ g => forward pair p g⟩

theorem det (pair : Bool) (D : Domain) (r : Radius) :
    Standard.deterministic pair D r ↔ Deterministic D r := by
  constructor
  · intro h
    cases h with
    | intro m a =>
      cases toStacks pair m with
      | intro M z =>
        refine ⟨M,?_⟩
        intro n g w u
        exact (Resize.fixed (z n g) r g).mpr (a.right n g w u)
  · intro h
    cases h with
    | intro m a =>
      cases toTapes pair m with
      | intro M z =>
        refine ⟨M,fun j x => (z.left j x).left,?_⟩
        intro n g w u
        exact (Resize.fixed (z.right n g) r g).mpr (a n g w u)

theorem rand (pair : Bool) (D : Domain) (p : Cuts.Positive) :
    Standard.randomized pair D p ↔ Cuts.success D p := by
  constructor
  · intro h
    cases h with
    | intro m a =>
      cases toStacks pair m with
      | intro M z =>
        refine ⟨M,?_⟩
        intro n g w u
        exact Resize.real (z n g) g (a.right n g w u)
  · intro h
    cases h with
    | intro m a =>
      cases toTapes pair m with
      | intro M z =>
        refine ⟨M,z.left,?_⟩
        intro n g w u
        exact Resize.real (z.right n g) g (a n g w u)
#print axioms toStacks
#print axioms toTapes
#print axioms det
#print axioms rand
end SatReview.Gen.Hist.VM.Standard
