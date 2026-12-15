import ResizeStage
namespace SatReview.Gen.Hist.VM.Resize
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def spare (b : Bits) := VM.zeros 8 ++ [b]
def stageP (m : Program) :=
  Flow.join (Attempt.sizeP m.clock) (Flow.join Stage (Flow.join Attempt.splitP
    (Flow.join Attempt.Trim (Patch.sampleP m))))

theorem stageOk (m : Program) (x b : Bits) (j : Nat) (h : fuel m x ≤ b.length) :
    Executes (stageP m) (port x (unary j []) (Resize.spare b))
      (desk (run m x (b.take (fuel m x))).snd [] j (VM.zeros 10)) := by
  let t := fuel m x
  let a := unary j []
  let r := a::VM.zeros 10
  have z := Attempt.measure m.clock x ([]::[]::[]::a::[]::Resize.spare b)
  have y := StageOk x (tally t) a b []
  have p := Attempt.splitOk x b t a (VM.zeros 10)
  have e := Attempt.TrimOk x (b.drop t) (tally t) (b.take t) r
  have u := Patch.sampleOk m x (b.take t) ([]::[]::[]::r) (blockLength h)
  exact Flow.link z (Flow.link y (Flow.link p (Flow.link e u)))
#print axioms stageOk
end SatReview.Gen.Hist.VM.Resize
