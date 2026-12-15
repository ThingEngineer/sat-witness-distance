import PatchWork
namespace SatReview.Gen.Hist.VM.Patch
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def work (m p : Program) := Flow.join Intake.Enter (Flow.join (bodyP m p) Patch.leave)
def cost (m p : Program) := Intake.clientFee m.clock 18 (work m p)

theorem client (m : Program) (L : Nat) (x : Bits) :
    OutputLaw.Client m.clock (Patch.cost m (Direct.program L)).clock
      (work m (Direct.program L)).code 18 x (answer m L x) := by
  apply Intake.pay _ _ (work m (Direct.program L))
  intro b h
  have t := bodyOk m (Direct.program L) x b h (Direct.report L x)
    (by rw [Direct.runReport]) (Patch.format L x)
  have w := leaveOk (answer m L x b) ([]::[]::[]::(run m x b).snd::VM.zeros 12)
  exact ⟨_,Active.chain (Intake.EnterOk x b [])
    (Active.chain (p:=bodyP m (Direct.program L)) t w)⟩

theorem bridge {n : Nat} (g : CNF n) {c d : Clock} {P : Listing} {k : Nat}
    {f : OutputLaw.Response} (a : OutputLaw.Client c d P k (putCNF g []) f)
    (h : AtLeast 2 3 (c.bound (putCNF g []).length)
      (fun b => Close Half g (SelfReduce.word n (f b)))) :
    AtLeast twoThirds.num twoThirds.den (fuel (OutputLaw.driver c d P k) (putCNF g []))
      (fun b => Close Half g (output (OutputLaw.driver c d P k) (putCNF g []) b n)) :=
  transport a (fun y => Close Half g (SelfReduce.word n y)) (fun y => halfCases g (SelfReduce.word n y)) h

def program (m : Program) (L : Nat) := OutputLaw.driver m.clock
  (Patch.cost m (Direct.program L)).clock (work m (Direct.program L)).code 18
theorem small : Eventually ordinary3 twoThirds → Randomized ordinary3 twoThirds := by
  intro a
  cases a with
  | intro m p =>
    cases p with
    | intro L h =>
      refine ⟨program m L,?_⟩
      intro n g w u
      unfold program
      exact bridge g (client m L (putCNF g []))
        (result m L g w u (fun l => h n g l w u))

theorem original : Question := Intake.original small
theorem both : DraftTargets ∧ Question := ⟨Intake.draft,original⟩
#print axioms client
#print axioms bridge
#print axioms small
#print axioms original
#print axioms both
end SatReview.Gen.Hist.VM.Patch
