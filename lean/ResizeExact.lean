import ResizeMachine
namespace SatReview.Gen.Hist.VM.Resize
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
open Measure
def Aligned (j : Nat) (a b : Experiment) := Match (Measure.change (Resize.fit j) a) b
def Exact (j : Nat) (b : Experiment) :=
  (b.reply []).length = j ∧ ∀ t : Bits, t.length = b.slots → (b.reply t).length = j

variable {n : Nat} {a b : Experiment}
theorem exactLength (h : Aligned n a b) : Exact n b := by
  constructor
  · rw [← h.fixed]
    exact Resize.length _ _
  · exact Measure.all (E:=fun v => v.length = n) h.law (fun _ => Decidable.em _)
      (fun _ _ => Resize.length _ _)

def near (r : Radius) (g : CNF n) (x : Bits) := Close r g (SelfReduce.word n x)
theorem fixed (h : Aligned n a b) (r : Radius) (g : CNF n) :
    Resize.near r g (b.reply []) ↔ Resize.near r g (a.reply []) := by
  rw [← h.fixed]
  exact closeEq g _ _

theorem real (h : Aligned n a b) (g : CNF n) {q : Cuts.Positive}
    (e : Cuts.meets q a.slots (fun t => Resize.near Half g (a.reply t))) :
    Cuts.meets q b.slots (fun t => Resize.near Half g (b.reply t)) := by
  apply Measure.real (E:=Resize.near Half g) h.law (fun _ => halfCases g _)
  cases e with
  | intro k z => exact ⟨k,tallyTransport _ _ _ (fun _ _ => (closeEq g _ _).symm) _ z.left,z.right⟩

theorem risk (h : Aligned n a b) (g : CNF n) {d : Nat}
    (e : Risk d a.slots (fun t => Resize.near Half g (a.reply t))) :
    Risk d b.slots (fun t => Resize.near Half g (b.reply t)) := by
  apply Measure.risk (E:=Resize.near Half g) h.law (fun _ => halfCases g _)
  cases e with
  | intro k z =>
    cases z with
    | intro i w => exact ⟨k,i,tallyTransport _ _ _ (fun _ _ => (closeEq g _ _).symm) _ w.left,w.right⟩
#print axioms exactLength
#print axioms fixed
#print axioms real
#print axioms risk
end SatReview.Gen.Hist.VM.Resize
