import Invoke
namespace SatReview.Gen.Hist.VM
open Names
def deterministicCode (m : Program) :=
  counter m.clock ++ (invoke m.code).map (relocate (counter m.clock).length)
def randomCode (m : Program) :=
  let p := (counter m.clock).length
  counter m.clock ++ (sampler.map (relocate p) ++ (invoke m.code).map (relocate (p+7)))

def invokeLimit (c : Clock) (s : Nat) := invokeTime s (c.bound s)
def randomTime (c : Clock) (s : Nat) :=
  let t := c.bound s
  counterTime c s + (3*t+(1+(2*t+1+invokeLimit c s)))

theorem deterministicGuest (m : Program) (x : Bits) (r : Bank) :
    Solves (deterministicCode m) (counting 0 x 0 r) (randomTime m.clock x.length) 0
      (fun _ => (run m x []).fst) := by
  have l := placed (deterministicCode m)
  unfold deterministicCode at l
  have h := placedParts l
  have v := h.right
  rw [Nat.zero_add] at v
  have a := counterRun m.clock h.left x r
  have z := shiftSolves (p:=(counter m.clock).length) v (invokeRun m.code x (tally (fuel m x)) r)
  unfold guest at z
  rw [tallyLen,zeroTape] at z
  exact Solves.lead a (z.weaken (Nat.le_trans (Nat.le_add_left _ _)
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _))))

theorem randomGuest (m : Program) (x : Bits) (r : Bank) :
    Solves (randomCode m) (counting 0 x 0 r) (randomTime m.clock x.length) (fuel m x)
      (fun b => (run m x b).fst) := by
  have l := placed (randomCode m)
  unfold randomCode at l
  dsimp only at l
  have h := placedParts l
  have v := h.right
  rw [Nat.zero_add] at v
  have p := placedParts v
  have a := counterRun m.clock h.left x r
  apply Solves.lead a
  apply sampleRun (p:=(counter m.clock).length) p.left x [] (fuel m x) ([]::r) (invokeLimit m.clock x.length)
  intro b e
  have z := shiftSolves (p:=(counter m.clock).length+7) p.right (invokeRun m.code x b r)
  unfold guest at z
  rw [e] at z
  exact z
#print axioms deterministicGuest
#print axioms randomGuest
end SatReview.Gen.Hist.VM
