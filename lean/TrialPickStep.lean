import TrialPair
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
def pickStep := loadBoth ;; selectGate ;; clearBoth
theorem pickStepOk {d : Nat} (i : Nat) (c x y : Wire) (g z o t u xs ys : Bits) (r : Bank)
    (hc : Fits d c) (hx : Fits d x) (hy : Fits d y) (hn : K (i+3) ≤ d) :
    Good d pickStep
      (staging g (valKey i) (digitsOf c) z o t u (packetWord (digitsOf x) xs)
        [] (packetWord (digitsOf y) ys) ++ r)
      (staging (tape (muxLog c x y i).gates g) (valKey (i+3)) (digitsOf c) z o t
        (packetWord (valKey (i+2)) u) xs [] ys ++ r) := by
  exact (loadBothOk x y g (valKey i) (digitsOf c) z o t u xs ys r hx.right hy.right).next
    ((selectGateOk i c x y g z o t u (xs::[]::ys::r) hc hx hy hn).next
      (clearBothOk x y _ (valKey (i+3)) (digitsOf c) z o t
        (packetWord (valKey (i+2)) u) xs ys r hx.right hy.right))
#print axioms pickStepOk
end SatReview.Gen.Hist.VM.Trial
