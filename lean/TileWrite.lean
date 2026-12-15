import SignalMachine
namespace SatReview.Gen.Hist.VM.Tile
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def tag := [true,true,true,true,true,true,true,true,true,true]
def issue := literal tag ;; spill 1 0 ;; put 0 false ;; spill 3 0 ;; spill 2 0 ;; put 0 true
def issued (x y : Aux) (i : Nat) (g : Bits) := pushGate (.maj x y root i true) g
theorem issueOk {x y : Aux} {d i : Nat} (g : Bits) (r : Bank)
    (a : x.pos = true) (b : y.pos = true)
    (p : (outKey x).length ≤ d) (q : (outKey y).length ≤ d) (l : (Signal.digit i).length ≤ d) :
    Good d issue (g::Signal.digit i::outKey x::outKey y::r)
      (issued x y i g::Signal.digit i::outKey x::outKey y::r) := by
  let t := Signal.digit i::outKey x::outKey y::r
  let s := tag++g
  let u := packetWord (Signal.digit i) s
  let v := packetWord (outKey y) (false::u)
  have h : Start.Cell t 1 (Signal.digit i) := ⟨[],outKey x::outKey y::r,rfl,rfl⟩
  have m : Start.Cell t 2 (outKey x) := ⟨[Signal.digit i],outKey y::r,rfl,rfl⟩
  have n : Start.Cell t 3 (outKey y) := ⟨[Signal.digit i,outKey x],r,rfl,rfl⟩
  have z : issued x y i g = true::packetWord (outKey x) v := by
    cases x with
    | mk i f => cases y with
      | mk j k =>
        cases f <;> cases k <;> first | rfl | (cases a <;> cases b)
  rw [z]
  exact (literalOk d tag g t).next ((saveCell h s l).next ((write d [] u t false).next
    ((saveCell n (false::u) q).next ((saveCell m v p).next
      (write d [] (packetWord (outKey x) v) t true)))))
#print axioms issueOk
end SatReview.Gen.Hist.VM.Tile
