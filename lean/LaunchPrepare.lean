import LaunchArrange
namespace SatReview.Gen.Hist.VM.Launch
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def pad (r : Bank) : Bank := []::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
def input (h : Head) (r : Bank) := Selector.start h ([]::[]::pad r)
def make {f g : Bits → Nat} (a : Calc f) (c : Calc g) :=
  Flow.join Survey.measure (Flow.join (Quotas.countVotes a) (Flow.join (Quotas.compute getN)
    (Flow.join seed (Flow.join (Survey.compute c) Arrange))))
def initialized (h : Head) (t k n : Nat) (r : Bank) :=
  Rounds.input h.x h.y h.tape h.level [] t k ([],2^n) r
theorem makeOk {f g : Bits → Nat} (a : Calc f) (c : Calc g) (h : Head) (r : Bank) :
    Executes (make a c) (Launch.input h r)
      (initialized h (g h.y) (f h.y) (counts h.y).fst r) := by
  let n := (counts h.y).fst
  let k := Roster.ticks (f h.y)
  let u := tally (Schedule.span h.y)
  let w := tally (Schedule.width h.y)
  let v := putNumber (2^n) [false]
  let z := pad r
  have i := Survey.measureOk h ([]::[]::z)
  have j := Quotas.countOk a h z
  have l := Quotas.computeOk getN h (k::[]::z)
  have e := seedOk h.x h.y h.tape h.level n u w (tally n) k z
  have b := Survey.computeOk c h (k::v::z)
  have t := ArrangeOk h.x h.y h.tape h.level (tally (g h.y)) u w (tally n) k v r
  exact Flow.link i (Flow.link j (Flow.link l (Flow.link e (Flow.link b t))))
#print axioms makeOk
end SatReview.Gen.Hist.VM.Launch
