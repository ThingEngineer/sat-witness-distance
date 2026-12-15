import ForgePaddedBins
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def streams (x : Input) (r : Bank) := bare (signs (record x).rows) (ownerBits (owners x)) r
def fromStreams := measure ;; produce

theorem directOk {d : Nat} (x : Input) (r : Bank) (l : 3*(owners x).length ≤ d)
    (h : keyLimit (owners x).length ≤ d) (v : (ownerBits (owners x)).length ≤ d)
    (a : (signs (record x).rows).length ≤ d) :
    Good d fromStreams (streams x r) (result x r) := by
  let xs := owners x
  let rs := (record x).rows
  let f := external xs.length rs 0 (fit _ _)
  let s := back f [false]
  let k := keyLimit xs.length
  have e : xs.length ≤ d := by
    have t := Nat.mul_le_mul_right xs.length (show 1 ≤ 3 by decide)
    rw [Nat.one_mul] at t
    exact Nat.le_trans t l
  have i := measureOk (signs rs) xs r a e (Nat.le_trans (keyRange x) h)
  have j := rowsOk e rs (fit _ _) (ownerBits xs::[]::markers k [false]::r)
  have w := paddedOk xs e k (keyRange x) h v s r
  have u := reduceOk e _ (physicalTriples x) (Nat.le_trans (countClauses x) l) ([]::[]::[]::r)
  have b : back (formula x) [false] = back (allCycles xs) s := backAppend _ _ _
  rw [b] at u
  unfold result
  rw [efficientExact]
  exact i.next (j.next (w.next u))
#print axioms directOk
end SatReview.Gen.Hist.VM.Forge
