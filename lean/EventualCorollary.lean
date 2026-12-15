import EventualSlice
namespace SatReview.Gen.Hist.VM.Eventual
open Names Iso Aff
open Cuts
def Covers (D : Domain) := ∀ n g, uniqueOn restricted3 n g → D n g
def Inside (D : Domain) := ∀ n g, D n g → ordinary3 n g

theorem hard {D : Domain} (a : Covers D) {q : Chance} (h : Eventually D q) : RPEqNP := by
  apply Cook.randomized (q:=q)
  cases h with
  | intro m p =>
    cases p with
    | intro L f =>
      refine ⟨Patch.program m L,?_⟩
      intro n g w u
      unfold Patch.program
      exact passRate q g (Patch.client m L (putCNF g []))
        (fill q m L g (classWidth g w.left) u (fun l => f n g l (a n g w) u))

theorem fixed {D : Domain} (a : Covers D) {x : Positive} (l : x.lower half)
    (h : Late D x) : RPEqNP := by
  cases slice l h with
  | intro _ e => exact hard a e

theorem exp {D : Domain} (b : Inside D) (h : RPEqNP) : Exponential D := by
  cases Intake.exponential h with
  | intro m w => exact ⟨m,fun n g z => w n g (b n g z)⟩

theorem high {D : Domain} (a : Covers D) (b : Inside D) : High D ↔ RPEqNP :=
  ⟨fun h => hard a (highEventually D h),fun h => exponentialHigh D (Eventual.exp b h)⟩

theorem sandwich {D : Domain} (a : ∀ n g, restricted3 n g → D n g) (b : Inside D) :
    Cuts.Det D ∧ Rand D ∧ (High D ↔ RPEqNP) ∧ (High (uniqueOn D) ↔ RPEqNP) :=
  ⟨extendDet (detSandwich Intake.reductions D a b),extendRand (randSandwich Intake.reductions D a b),
    high (fun n g w => a n g w.left) b,high (fun n g w => ⟨a n g w.left,w.right⟩)
      (fun n g w => b n g w.left)⟩

theorem manuscript : Manuscript ∧ Question ∧
    (∀ D, Covers D → ∀ x : Positive, x.lower half → Late D x → RPEqNP) ∧
    (RPEqNP → Exponential ordinary3) :=
  ⟨Cuts.combined.left,Patch.original,fun _ a _ => fixed a,Intake.exponential⟩
#print axioms hard
#print axioms fixed
#print axioms exp
#print axioms high
#print axioms sandwich
#print axioms manuscript
end SatReview.Gen.Hist.VM.Eventual
