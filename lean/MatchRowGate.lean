import StampSelect
namespace SatReview.Gen.Hist.VM.MatchRow
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def pattern (p q : Bool) := [p,q,false,true,true,true,true,true,true,false]
def maj (p q : Bool) := literal (MatchRow.pattern p q) ;; spill 1 0 ;; put 0 false ;;
  spill 3 0 ;; spill 2 0 ;; put 0 true
def emitted (a x : Aux) (i : Nat) (g : Bits) := pushGate (.maj a x (inv root) i false) g
theorem majOk {d i : Nat} (a x : Aux) (g : Bits) (r : Bank)
    (p : (outKey a).length ≤ d) (q : (outKey x).length ≤ d) (l : (Signal.digit i).length ≤ d) :
    Good d (MatchRow.maj a.pos x.pos) (g::Signal.digit i::outKey a::outKey x::r)
      (emitted a x i g::Signal.digit i::outKey a::outKey x::r) := by
  let t := Signal.digit i::outKey a::outKey x::r
  let s := MatchRow.pattern a.pos x.pos++g
  let u := packetWord (Signal.digit i) s
  let v := packetWord (outKey x) (false::u)
  have h : Start.Cell t 1 (Signal.digit i) := ⟨[],outKey a::outKey x::r,rfl,rfl⟩
  have m : Start.Cell t 2 (outKey a) := ⟨[Signal.digit i],outKey x::r,rfl,rfl⟩
  have n : Start.Cell t 3 (outKey x) := ⟨[Signal.digit i,outKey a],r,rfl,rfl⟩
  exact (literalOk d (MatchRow.pattern a.pos x.pos) g t).next ((saveCell h s l).next
    ((write d [] u t false).next ((saveCell n (false::u) q).next ((saveCell m v p).next
      (write d [] (packetWord (outKey a) v) t true)))))
#print axioms majOk
end SatReview.Gen.Hist.VM.MatchRow
