import SiftReverse
namespace SatReview.Gen.Hist.VM.Sift
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def recover (b : Bool) := if b then put 4 true else
  put 4 false ;; put 4 true ;; put 5 false ;; put 5 true
def result (xs : List Nat) (z : Bits) (r : Bank) :=
  state [] (Roster.ticks xs.length) (putList putNumber xs z) r
theorem restore (d : Nat) (xs : List Nat) (z : Bits) (r : Bank) :
    Good d (Forge.fork 4 recover) (result xs z r) (result (nonempty xs) z r) := by
  let w : Bank := [[],[],[],[]]
  cases xs with
  | cons x xs =>
    let a := Roster.ticks xs.length
    let t := putList putNumber (x::xs) z
    exact chooseBit w a (t::r) true recover (Forge.write d w a (t::r) true)
  | nil =>
    let t := (false::z)::r
    have a := Forge.write d w [] t false
    have b := Forge.write d w [false] t true
    have c := Forge.write d [[],[],[],[],[true,false]] (false::z) r false
    have e := Forge.write d [[],[],[],[],[true,false]] (false::false::z) r true
    exact chooseBit w [] t false recover (a.next (b.next (c.next e)))
def finish := put 5 false ;; each 3 Sift.pop ;; Forge.fork 4 recover
theorem finishOk {d : Nat} (xs : List Nat) (h : fits d xs) (m : xs.length ≤ d)
    (z : Bits) (r : Bank) :
    Good d Sift.finish (state (stack xs [false]) (Roster.ticks xs.length) z r)
      (result (nonempty xs) z r) := by
  let c := Roster.ticks xs.length
  have v := Forge.write d [[],[],[],stack xs [false],c] z r false
  have a := Forge.Walk.exit [[],[],[]] [] (c::putList putNumber xs z::r)
    (Sift.reverse xs h [false] c z r) m
  exact v.next (a.next (restore d xs z r))
#print axioms restore
#print axioms finishOk
end SatReview.Gen.Hist.VM.Sift
