import DividerSeedInput
namespace SatReview.Gen.Hist.VM.Divider
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def launch := SeedInput ;; each 20 primeBit
def inletD (a : Plan) (g : Bits) (r : Bank) :=
  seed a.e 0 g (valKey a.i) (valKey (a.e+2)) (Trial.pack a.x.reverse [])
    (markers a.n [false]) (Forge.binary a.b) ++ ([]::[]::r)
theorem launchOk {a : Plan} {d : Nat} (h : Suitable a d) (g : Bits) (r : Bank) :
    Good d launch (inletD a g r) (beginD a g r) := by
  let m := markers a.n [false]
  let i := valKey a.i
  let o := valKey (a.e+2)
  let s := Trial.pack a.x.reverse []
  let b := Forge.binary a.b
  have hm : m.length ≤ d := Nat.le_trans (Nat.le_of_eq (markersLen _ _)) h.width
  have p := SeedInputOk g i (valKey (a.e+1)) o s m b r hm
  have t := zeroWalk h.constants g i o s m b r (widthD a) [false]
  have u := Forge.Walk.exit (seed a.e (widthD a) g i o s m b) []
    (markers (widthD a) [false]::r) t h.width
  rw [beginD,resting,finishRound,reverseZeros]
  exact p.next u

def divideCode := launch ;; rounds
theorem generate {a : Plan} {d : Nat} (h : Suitable a d) (g : Bits) (r : Bank) :
    Good d divideCode (inletD a g r) (endD a g r) :=
  (launchOk h g r).next (roundsOk h g r)
#print axioms launchOk
#print axioms generate
end SatReview.Gen.Hist.VM.Divider
