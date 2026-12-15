import DecisionReturn
namespace SatReview.Gen.Hist.VM.Decision
open Names Iso Aff
open Iso.Budget
def charge {f g : Nat → Nat} (s : Budget f) (t : Budget g) :
    Budget (fun n => time (f n) (g n)) :=
  let s2 := timesK 2 s
  let t2 := timesK 2 t
  let one := fixed 1
  let move := ((s2.add s2).add t2).add t2
  let z := ((t.add (s.add (fixed 0))).add t2).add one
  (move.add one).add (t2.add (one.add (z.add (z.add z))))

theorem decideRun (m : Program) (x b : Bits) (h : b.length = fuel m x) (r : Bank) :
    Runs (machine m.code) (x::[]::b::[]::r) (time x.length (fuel m x))
      ([]::[]::[]::[(run m x b).fst]::r) := by
  have e := simulateRun m.code x b r
  rw [h] at e
  exact e

theorem bounded (m : Program) (x b : Bits) (h : b.length = fuel m x) (r : Bank) :
    Runs (machine m.code) (x::[]::b::[]::r)
      ((charge Budget.size (clockBudget m.clock)).clock.bound x.length)
      ([]::[]::[]::[(run m x b).fst]::r) :=
  Route.weaken (decideRun m x b h r) ((charge Budget.size (clockBudget m.clock)).covers _)
#print axioms decideRun
#print axioms bounded
end SatReview.Gen.Hist.VM.Decision
