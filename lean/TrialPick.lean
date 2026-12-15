import TrialMux2
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
def selectGate := muxA ;; muxB ;; muxC

theorem selectGateOk {d : Nat} (i : Nat) (c x y : Wire) (g z o t u : Bits) (r : Bank)
    (hc : Fits d c) (hx : Fits d x) (hy : Fits d y) (hn : K (i+3) ≤ d) :
    Good d selectGate
      (g::valKey i::digitsOf c::digitsOf x::z::o::digitsOf y::[]::[]::[]::t::u::r)
      (tape (muxLog c x y i).gates g::valKey (i+3)::digitsOf c::digitsOf x::z::o::
        digitsOf y::[]::[]::[]::t::packetWord (valKey (i+2)) u::r) := by
  have b := Start.earlier hn
  have a := muxAOk i c x y g z o t u r hc.right hx.right (Start.earlier b)
  have result := a.next ((muxBOk i c x y _ z o t u r hc.right hy.right b).next
    (muxCOk i c x y _ z o t u r hn))
  rw [raise hc,raise hx,raise hy] at result
  exact result
#print axioms selectGateOk
end SatReview.Gen.Hist.VM.Trial
