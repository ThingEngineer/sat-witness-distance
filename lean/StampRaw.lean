import TileFresh
namespace SatReview.Gen.Hist.VM.Stamp
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def pattern (a b c : Bool) := [false,a,b,c,true,true,true,false]
def raw (a b c : Bool) :=
  literal (Stamp.pattern a b c) ;; spill 2 0 ;; put 0 false ;; spill 1 0 ;; put 0 true
theorem rawOk {d : Nat} (a b : Aux) (f : Bool) (g : Bits) (r : Bank)
    (p : (outKey a).length ≤ d) (q : (outKey b).length ≤ d) :
    Good d (raw a.pos f b.pos) (g::outKey a::outKey b::r)
      (pushGate (.raw a ⟨0,f⟩ b) g::outKey a::outKey b::r) := by
  let t := outKey a::outKey b::r
  let s := Stamp.pattern a.pos f b.pos++g
  let v := packetWord (outKey b) s
  have h : Start.Cell t 1 (outKey a) := ⟨[],outKey b::r,rfl,rfl⟩
  have k : Start.Cell t 2 (outKey b) := ⟨[outKey a],r,rfl,rfl⟩
  exact (literalOk d (Stamp.pattern a.pos f b.pos) g t).next
    ((saveCell k s q).next ((write d [] v t false).next
    ((saveCell h (false::v) p).next (write d [] (packetWord (outKey a) (false::v)) t true))))
def duo (a b : Bool) := raw (!a) false b ;; raw a true (!b)
def signedBit (x : Aux) (b : Bool) := if b then x else inv x
def gates (a x : Aux) (b : Bool) : Gates :=
  [.raw (inv a) (inv root) (signedBit x b),.raw a root (inv (signedBit x b))]
#print axioms rawOk
end SatReview.Gen.Hist.VM.Stamp
