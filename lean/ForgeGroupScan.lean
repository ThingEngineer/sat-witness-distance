import ForgeReverse
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
variable {n d : Nat}
def scanKeys := put 4 false ;; put 5 false ;; each 11 inspectKey ;; wipe 1 ;; put 11 false ;; each 5 returnKey

theorem scanKeysOk (l : n ≤ d) (es : List (Entry n)) (j : Nat)
    (o : inOrder es 0) (h : keysFit es d) (k : es.length ≤ d) (v : j ≤ d)
    (t m : Bits) (r : Bank) :
    Good d scanKeys (desk [] t (m::keyData es::binary j::r))
      (window [] [] [] [] (points (selectKey j es [])) [] t (m::keyData es::binary j::r)) := by
  let E := keyData es
  let J := binary j
  let G := points (selectKey j es [])
  let U := keyTemp es [false]
  let I := binary es.length
  let z := []::[]::[]::t::m::E::J::r
  have a := write d [[],[],[],[]] [] ([]::z) false
  have b := write d [[],[],[],[],[false]] [] z false
  have c := Walk.exit [[],I,[],[],G,U,[],[],[],t,m] [] (J::r)
    (sweep l es 0 j o h v [] [false] t m r) k
  have f := clearAt [[]] I ([]::[]::G::U::[]::[]::[]::t::m::[]::J::r)
    (Nat.le_trans (binSize _) k)
  have g := write d [[],[],[],[],G,U,[],[],[],t,m] [] (J::r) false
  have u := Walk.exit [[],[],[],[],G] [] z (returnAll es h G [false] t m J r) k
  exact a.next (b.next (c.next (f.next (g.next u))))
#print axioms scanKeysOk
end SatReview.Gen.Hist.VM.Forge
