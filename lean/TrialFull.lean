import TrialSave
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
def keep (sub : Bool) := lowXor sub ;; spill 1 11 ;; sumXor ;; lowAnd sub ;; carryAnd ;; carryOr ;; clearTemp

theorem keepOk (sub : Bool) {d : Nat} (i c y : Nat) (x : Wire) (g z o t u : Bits) (r : Bank)
    (hx : (digitsOf x).length ≤ d) (hy : (valKey y).length ≤ d)
    (hc : (valKey c).length ≤ d) (hn : K (i+5) ≤ d) :
    Good d (keep sub)
      (g::valKey i::valKey c::digitsOf x::z::o::valKey y::[]::[]::[]::t::u::r)
      (tape (fullLog (Start.high x) ⟨y,true,!sub⟩ (plain c) i).gates g::
        valKey (i+5)::valKey (i+4)::digitsOf x::z::o::[]::[]::[]::[]::t::packetWord (valKey (i+1)) u::r) := by
  have b := Start.earlier hn
  have tb := Start.earlier b
  have uBound := Start.earlier tb
  exact (lowXorOk sub i c y x g z o (t::u::r) hx hy (Start.earlier uBound)).next
    ((remember i c y x _ z o t u r (Start.earlier uBound)).next
    ((sumXorOk i c y x _ z o (t::packetWord (valKey (i+1)) u::r) hc uBound).next
      ((lowAndOk sub i c y x _ z o (t::packetWord (valKey (i+1)) u::r) hx hy tb).next
        ((carryAndOk i c y x _ z o (t::packetWord (valKey (i+1)) u::r) hc b).next
          ((carryOrOk i c y x _ z o (t::packetWord (valKey (i+1)) u::r) hc hn).next (clearTempOk i y x _ z o (t::packetWord (valKey (i+1)) u::r) hy hn))))))
#print axioms keepOk
end SatReview.Gen.Hist.VM.Trial
