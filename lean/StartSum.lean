import StartCarryOr
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
def clearTemp := wipe 6 ;; wipe 7 ;; wipe 8 ;; wipe 9

theorem clearTempOk {d : Nat} (i y : Nat) (x : Wire) (g z o : Bits) (r : Bank)
    (hy : (valKey y).length ≤ d) (hn : K (i+5) ≤ d) :
    Good d clearTemp (g::valKey (i+5)::valKey (i+4)::digitsOf x::z::o::valKey y::valKey i::valKey (i+2)::valKey (i+3)::r)
      (g::valKey (i+5)::valKey (i+4)::digitsOf x::z::o::[]::[]::[]::[]::r) := by
  have hi := earlier (earlier hn)
  have h0 := clearAt [g,valKey (i+5),valKey (i+4),digitsOf x,z,o] (valKey y) (valKey i::valKey (i+2)::valKey (i+3)::r) (hy)
  have h1 := clearAt [g,valKey (i+5),valKey (i+4),digitsOf x,z,o,[]] (valKey i) (valKey (i+2)::valKey (i+3)::r) (keyShort (earlier (earlier (earlier hi))))
  have h2 := clearAt [g,valKey (i+5),valKey (i+4),digitsOf x,z,o,[],[]] (valKey (i+2)) (valKey (i+3)::r) (keyShort (earlier hi))
  have h3 := clearAt [g,valKey (i+5),valKey (i+4),digitsOf x,z,o,[],[],[]] (valKey (i+3)) (r) (keyShort hi)
  exact h0.next (h1.next (h2.next (h3)))

def sumCode := lowXor ;; sumXor ;; lowAnd ;; carryAnd ;; carryOr ;; clearTemp

theorem sumOk {d : Nat} (i c y : Nat) (x : Wire) (g z o : Bits) (r : Bank)
    (hx : (digitsOf x).length ≤ d) (hy : (valKey y).length ≤ d)
    (hc : (valKey c).length ≤ d) (hn : K (i+5) ≤ d) :
    Good d sumCode
      (g::valKey i::valKey c::digitsOf x::z::o::valKey y::[]::[]::[]::r)
      (tape (addGates (high x) (plain y) (plain c) i) g::
        valKey (i+5)::valKey (i+4)::digitsOf x::z::o::[]::[]::[]::[]::r) := by
  have b := earlier hn
  have t := earlier b
  have u := earlier t
  exact (lowXorOk i c y x g z o r hx hy (earlier u)).next
    ((sumXorOk i c y x _ z o r hc u).next
      ((lowAndOk i c y x _ z o r hx hy t).next
        ((carryAndOk i c y x _ z o r hc b).next
          ((carryOrOk i c y x _ z o r hc hn).next (clearTempOk i y x _ z o r hy hn)))))
#print axioms clearTempOk
#print axioms sumOk
end SatReview.Gen.Hist.VM.Start
