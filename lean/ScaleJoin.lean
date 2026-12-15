import ScaleCount
namespace SatReview.Gen.Hist.VM.Scale
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def scaleCode := Copy ;; each 6 stepC ;; productCode ;; each 7 twiceCode
def initial (q j : Nat) (ys : List Nat) (r : Bank) :=
  Forge.binary q::[]::[]::[]::[]::[]::Mask.table ys::Roster.ticks j::[]::[]::r
def output (q j : Nat) (ys : List Nat) (r : Bank) :=
  finalState (q*2^j) (q*ys.length) ys.length (Mask.table ys::r)

theorem scaleOk {d : Nat} (q j : Nat) (ys : List Nat) (r : Bank)
    (l : (Mask.table ys).length ≤ d) (k : j ≤ d) (h : (Forge.binary q).length+ys.length ≤ d) :
    Good d scaleCode (initial q j ys r) (output q j ys r) := by
  let a := Forge.binary q
  let t := Roster.ticks j
  let v := Mask.table ys
  let n := ys.length
  have w := Nat.le_trans (countBound ys) l
  have p := counted a t v 0 ys r l w
  have u := Forge.Walk.exit [a,[],[],[],tally n,[]] [] (t::Forge.binary n::v::r) p w
  exact (CopyOk a v t r l).next (u.next
    ((productOk q n ([]::t::Forge.binary n::v::r) h).next
      (shiftOk q (q*n) n j (v::r) k)))
#print axioms scaleOk
end SatReview.Gen.Hist.VM.Scale
